import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty-one: two-level scalar classification

The critical point is approximately
`1.053975497208791655568097728430543426510271991463931874916270318778574028115915980471221590156874667`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^54`, strictly below `1/10^52`.  The negative
coefficient bound is certified by `(50/51)^101 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`1327295945077820571243415105859007925838452277377682900/1000000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyOneNum (r : ℝ) : ℝ :=
  r ^ 101 + 202 * r ^ 51 - 202 * r ^ 50 - 4

noncomputable def fFiftyOneDen (r : ℝ) : ℝ := (r ^ 51 + 2) * (r ^ 50 + 2)

noncomputable def fFiftyOne (r : ℝ) : ℝ := fFiftyOneNum r / fFiftyOneDen r

noncomputable def critFiftyOne (r : ℝ) : ℝ :=
  2500 * r ^ 102 - 2601 * r ^ 101 - 404 * r ^ 51 - 10404 * r + 10000

noncomputable def critFiftyOneDeriv (r : ℝ) : ℝ :=
  255000 * r ^ 101 - 262701 * r ^ 100 - 20604 * r ^ 50 - 10404

noncomputable def capNormFiftyOne (t : ℝ) : ℝ :=
  51 / (1 + 2 * t ^ 51) - 50 / (1 + 2 * t ^ 50)

lemma menuCoeff_fiftyOne_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 51 (witnessQ r) a =
      if a = 0 then
        r ^ 50 * (r ^ 51 + 102 * r - 100) / ((r ^ 51 + 2) * (r ^ 50 + 2))
      else
        (-50 * r ^ 51 + 51 * r ^ 50 + 2) / ((r ^ 51 + 2) * (r ^ 50 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyOneDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFiftyOneDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h50 : (11 : ℝ) ≤ r ^ 50 :=
    (by norm_num : (11 : ℝ) ≤ (21 / 20 : ℝ) ^ 50).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 50)
  have hlin : (5049 : ℝ) ≤ 255000 * r - 262701 := by linarith
  have hp0 : 0 ≤ r ^ 50 := pow_nonneg hr0 50
  have hp2 : 0 ≤ (r ^ 50) ^ 2 := sq_nonneg _
  have hstep1 : (5049 : ℝ) * (r ^ 50) ^ 2 ≤
      (255000 * r - 262701) * (r ^ 50) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (11 : ℝ) * r ^ 50 ≤ (r ^ 50) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h50 hp0
  have hstep2 : (5049 * 11 : ℝ) * r ^ 50 ≤ (5049 : ℝ) * (r ^ 50) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyOneDeriv r =
      (255000 * r - 262701) * (r ^ 50) ^ 2 - 20604 * r ^ 50 - 10404 := by
    unfold critFiftyOneDeriv
    ring
  have hlow : (34935 : ℝ) * r ^ 50 - 10404 ≤ critFiftyOneDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h50]


lemma fiftyOne_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -50 * r ^ 51 + 51 * r ^ 50 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h50 : (11 : ℝ) ≤ r ^ 50 :=
    (by norm_num : (11 : ℝ) ≤ (21 / 20 : ℝ) ^ 50).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 50)
  have hlin : (1 : ℝ) ≤ 50 * r - 51 := by linarith
  have hprod : (11 : ℝ) * 1 ≤ r ^ 50 * (50 * r - 51) :=
    mul_le_mul h50 hlin (by norm_num) (pow_nonneg hrpos.le 50)
  have hfactor : -50 * r ^ 51 + 51 * r ^ 50 + 2 =
      2 - r ^ 50 * (50 * r - 51) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyOneDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyOneDen r := by
  unfold fFiftyOneDen
  positivity

lemma fFiftyOne_inv_eq_capNormFiftyOne {t : ℝ} (ht : 0 < t) :
    fFiftyOne (1 / t) = 2 * capNormFiftyOne t - 1 := by
  unfold fFiftyOne fFiftyOneNum fFiftyOneDen capNormFiftyOne
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-fiftyOne absolute coefficient sum is `fFiftyOne`. -/
lemma sum_abs_menuCoeff_fiftyOne_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 51
      (witnessQ r) a|) = fFiftyOne r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 51 + 2) * (r ^ 50 + 2) := by positivity
  have hc0num : 0 < r ^ 50 * (r ^ 51 + 102 * r - 100) := by
    apply mul_pos (pow_pos hrpos 50)
    nlinarith [pow_pos hrpos 51, hr]
  have hc0 : 0 < r ^ 50 * (r ^ 51 + 102 * r - 100) /
      ((r ^ 51 + 2) * (r ^ 50 + 2)) := div_pos hc0num hD
  have hcrnum : -50 * r ^ 51 + 51 * r ^ 50 + 2 < 0 :=
    fiftyOne_negative_numerator_neg hr
  have hcr : (-(50 * r ^ 51) + 51 * r ^ 50 + 2) /
      ((r ^ 51 + 2) * (r ^ 50 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fiftyOne_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFiftyOne fFiftyOneNum fFiftyOneDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyOneNum (r : ℝ) :
    HasDerivAt fFiftyOneNum (101 * r ^ 100 + 10302 * r ^ 50 - 10100 * r ^ 49) r := by
  unfold fFiftyOneNum
  convert (((hasDerivAt_pow 101 r).add ((hasDerivAt_pow 51 r).const_mul (202 : ℝ))).sub
    ((hasDerivAt_pow 50 r).const_mul (202 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFiftyOne {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFiftyOne
      (-4 * r ^ 49 * critFiftyOne r / ((r ^ 51 + 2) ^ 2 * (r ^ 50 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyOneNum (101 * r ^ 100 + 10302 * r ^ 50 - 10100 * r ^ 49) r :=
    hasDerivAt_fFiftyOneNum r
  have hD : HasDerivAt fFiftyOneDen
      ((51 * r ^ 50) * (r ^ 50 + 2) + (r ^ 51 + 2) * (50 * r ^ 49)) r := by
    unfold fFiftyOneDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 51 + 2) (51 * r ^ 50) r := by
      simpa using (hasDerivAt_pow 51 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 50 + 2) (50 * r ^ 49) r := by
      simpa using (hasDerivAt_pow 50 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyOneDen r ≠ 0 := (fFiftyOneDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFiftyOne
  refine h.congr_deriv ?_
  unfold critFiftyOne fFiftyOneNum fFiftyOneDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFiftyOne (r : ℝ) :
    HasDerivAt critFiftyOne (critFiftyOneDeriv r) r := by
  unfold critFiftyOne critFiftyOneDeriv
  convert (((((hasDerivAt_pow 102 r).const_mul (2500 : ℝ)).sub
    ((hasDerivAt_pow 101 r).const_mul (2601 : ℝ))).sub
    ((hasDerivAt_pow 51 r).const_mul (404 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (10404 : ℝ))) |>.add_const 10000 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFiftyOne : StrictMonoOn critFiftyOne (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFiftyOne r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFiftyOne r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFiftyOneDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFiftyOne : ℝ :=
  1053975497208791655568097728430543426510271991463931874916270 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFiftyOne : ℝ :=
  1053975497208791655568097728430543426510271991463931874916271 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFiftyOne_interval_width :
    maximizerUpperFiftyOne - maximizerLowerFiftyOne =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiftyOne, maximizerLowerFiftyOne]

lemma maximizerUpperFiftyOne_lt_53_50 :
    maximizerUpperFiftyOne < 53 / 50 := by
  norm_num [maximizerUpperFiftyOne]

lemma critFiftyOne_lower_neg : critFiftyOne maximizerLowerFiftyOne < 0 := by
  norm_num [critFiftyOne, maximizerLowerFiftyOne]

lemma critFiftyOne_upper_pos : 0 < critFiftyOne maximizerUpperFiftyOne := by
  norm_num [critFiftyOne, maximizerUpperFiftyOne]

lemma exists_critFiftyOne_root :
    ∃ r ∈ Ioo maximizerLowerFiftyOne maximizerUpperFiftyOne, critFiftyOne r = 0 := by
  have hcont : ContinuousOn critFiftyOne
      (Icc maximizerLowerFiftyOne maximizerUpperFiftyOne) := by
    unfold critFiftyOne
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiftyOne maximizerLowerFiftyOne)
      (critFiftyOne maximizerUpperFiftyOne) := by
    constructor
    · exact critFiftyOne_lower_neg.le
    · exact critFiftyOne_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFiftyOne, maximizerUpperFiftyOne] :
      maximizerLowerFiftyOne ≤ maximizerUpperFiftyOne) hcont hzero
  have hrlow : r ≠ maximizerLowerFiftyOne := by
    intro h
    subst r
    exact (ne_of_lt critFiftyOne_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFiftyOne := by
    intro h
    subst r
    exact (ne_of_gt critFiftyOne_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFiftyOne_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyOne r₀ = 0) : critFiftyOne r < 0 := by
  have hlt := strictMonoOn_critFiftyOne hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFiftyOne_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyOne r₀ = 0) : 0 < critFiftyOne r := by
  have hlt := strictMonoOn_critFiftyOne hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFiftyOne_Ici : ContinuousOn fFiftyOne (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFiftyOne (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFiftyOne_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyOne r₀ = 0) : 0 < deriv fFiftyOne r := by
  rw [(hasDerivAt_fFiftyOne (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyOne_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 49 * critFiftyOne r := by
    have hpos : 0 < (4 * r ^ 49) * (-critFiftyOne r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFiftyOne_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyOne r₀ = 0) : deriv fFiftyOne r < 0 := by
  rw [(hasDerivAt_fFiftyOne (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyOne_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 49 * critFiftyOne r < 0 := by
    have hpos : 0 < (4 * r ^ 49) * critFiftyOne r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFiftyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyOne maximizerUpperFiftyOne,
      critFiftyOne r₀ = 0 ∧
      IsMaxOn fFiftyOne (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyOne r < fFiftyOne r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyOne_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFiftyOne := by
      norm_num [maximizerLowerFiftyOne]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFiftyOne (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFiftyOne_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFiftyOne_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFiftyOne (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFiftyOne_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFiftyOne_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFiftyOneNum (r : ℝ) : ℝ :=
  101 * r ^ 51 + 10302 * r - 10100

noncomputable def criticalValueFiftyOneDen (r : ℝ) : ℝ :=
  101 * r ^ 51 + 102 * r + 100

noncomputable def criticalValueFiftyOne (r : ℝ) : ℝ :=
  criticalValueFiftyOneNum r / criticalValueFiftyOneDen r

lemma criticalValueFiftyOneDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyOneDen r := by
  unfold criticalValueFiftyOneDen
  positivity

lemma fFiftyOne_eq_criticalValueFiftyOne_of_critFiftyOne_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiftyOne r = 0) : fFiftyOne r = criticalValueFiftyOne r := by
  have hD : 0 < fFiftyOneDen r := fFiftyOneDen_pos hr
  have hB : 0 < criticalValueFiftyOneDen r := criticalValueFiftyOneDen_pos hr.le
  change fFiftyOneNum r / fFiftyOneDen r = criticalValueFiftyOneNum r / criticalValueFiftyOneDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyOneNum r * criticalValueFiftyOneDen r -
      criticalValueFiftyOneNum r * fFiftyOneDen r = 4 * critFiftyOne r := by
    unfold fFiftyOneNum fFiftyOneDen criticalValueFiftyOneNum criticalValueFiftyOneDen critFiftyOne
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyOneNum (r : ℝ) :
    HasDerivAt criticalValueFiftyOneNum (5151 * r ^ 50 + 10302) r := by
  unfold criticalValueFiftyOneNum
  convert (((hasDerivAt_pow 51 r).const_mul (101 : ℝ)).add
    ((hasDerivAt_id r).const_mul (10302 : ℝ))) |>.sub_const 10100 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyOneDen (r : ℝ) :
    HasDerivAt criticalValueFiftyOneDen (5151 * r ^ 50 + 102) r := by
  unfold criticalValueFiftyOneDen
  convert (((hasDerivAt_pow 51 r).const_mul (101 : ℝ)).add
    ((hasDerivAt_id r).const_mul (102 : ℝ))) |>.add_const 100 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyOne {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFiftyOne
      (1030200 * (-50 * r ^ 51 + 51 * r ^ 50 + 2) / (criticalValueFiftyOneDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyOneNum (5151 * r ^ 50 + 10302) r :=
    hasDerivAt_criticalValueFiftyOneNum r
  have hD : HasDerivAt criticalValueFiftyOneDen (5151 * r ^ 50 + 102) r :=
    hasDerivAt_criticalValueFiftyOneDen r
  have hne : criticalValueFiftyOneDen r ≠ 0 := (criticalValueFiftyOneDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFiftyOne
  refine h.congr_deriv ?_
  have hB : 0 < 101 * r ^ 51 + 102 * r + 100 := by positivity
  unfold criticalValueFiftyOneNum criticalValueFiftyOneDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFiftyOne :
    StrictAntiOn criticalValueFiftyOne (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFiftyOne (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFiftyOne hr0).deriv]
    have hnum : 1030200 * (-50 * r ^ 51 + 51 * r ^ 50 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fiftyOne_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyOneDen_pos hr0))


noncomputable def maximumLowerFiftyOne : ℝ :=
  1327295945077820571243415105859007925838452277377682899 / 1000000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFiftyOne : ℝ :=
  1327295945077820571243415105859007925838452277377682900 / 1000000000000000000000000000000000000000000000000000000
noncomputable def fiftyOneWitnessValue : ℝ :=
  1327295945077820571243415105859007925838452277377682899 / 1000000000000000000000000000000000000000000000000000000
noncomputable def fiftyOneCap : ℝ := maximumUpperFiftyOne
noncomputable def fiftyOnePos : ℝ := (fiftyOneCap + 1) / 2

lemma maximumLowerFiftyOne_le_criticalValueFiftyOne_upper :
    maximumLowerFiftyOne ≤ criticalValueFiftyOne maximizerUpperFiftyOne := by
  norm_num [maximumLowerFiftyOne, criticalValueFiftyOne, criticalValueFiftyOneNum,
    criticalValueFiftyOneDen, maximizerUpperFiftyOne]

lemma criticalValueFiftyOne_lower_le_maximumUpperFiftyOne :
    criticalValueFiftyOne maximizerLowerFiftyOne ≤ maximumUpperFiftyOne := by
  norm_num [maximumUpperFiftyOne, criticalValueFiftyOne, criticalValueFiftyOneNum,
    criticalValueFiftyOneDen, maximizerLowerFiftyOne]

lemma fFiftyOne_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFiftyOne maximizerUpperFiftyOne)
    (hroot : critFiftyOne r₀ = 0) :
    maximumLowerFiftyOne ≤ fFiftyOne r₀ ∧ fFiftyOne r₀ ≤ maximumUpperFiftyOne := by
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyOne := by
    norm_num [maximizerLowerFiftyOne]
  have hUdom : 21 / 20 ≤ maximizerUpperFiftyOne := by
    norm_num [maximizerUpperFiftyOne]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFiftyOne_eq_criticalValueFiftyOne_of_critFiftyOne_eq_zero hrpos hroot
  have hlower : criticalValueFiftyOne maximizerUpperFiftyOne ≤ fFiftyOne r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyOne hrdom hUdom hr₀.2).le
  have hupper : fFiftyOne r₀ ≤ criticalValueFiftyOne maximizerLowerFiftyOne := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyOne hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFiftyOne_le_criticalValueFiftyOne_upper.trans hlower,
    hupper.trans criticalValueFiftyOne_lower_le_maximumUpperFiftyOne⟩

theorem exists_twoLevelFiftyOne_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyOne maximizerUpperFiftyOne,
      critFiftyOne r₀ = 0 ∧
      IsMaxOn fFiftyOne (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyOne r < fFiftyOne r₀) ∧
      maximumLowerFiftyOne ≤ fFiftyOne r₀ ∧ fFiftyOne r₀ ≤ maximumUpperFiftyOne := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFiftyOne_unique_maximizer
  have hbounds := fFiftyOne_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFiftyOne_value_width :
    maximumUpperFiftyOne - maximumLowerFiftyOne =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFiftyOne, maximumLowerFiftyOne]

lemma fFiftyOne_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFiftyOne r ≤ sharpMenuConstant 3 51 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 51) (c := fFiftyOne r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fiftyOne_twoLevel_of_cutoff_le hr)

lemma maximumLowerFiftyOne_le_sharpMenuConstant :
    maximumLowerFiftyOne ≤ sharpMenuConstant 3 51 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyOne_root
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyOne := by
    norm_num [maximizerLowerFiftyOne]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFiftyOne_maximizer_value_bounds hr₀ hroot).1.trans
    (fFiftyOne_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftyOneSign (t : ℝ) : ℝ :=
  10000 * t ^ 102 - 10404 * t ^ 101 - 404 * t ^ 51 - 2601 * t + 2500

lemma hasDerivAt_capNormFiftyOneSign (t : ℝ) :
    HasDerivAt capNormFiftyOneSign
      (1020000 * t ^ 101 - 1050804 * t ^ 100 - 20604 * t ^ 50 - 2601) t := by
  unfold capNormFiftyOneSign
  convert (((((hasDerivAt_pow 102 t).const_mul (10000 : ℝ)).sub
    ((hasDerivAt_pow 101 t).const_mul (10404 : ℝ))).sub
    ((hasDerivAt_pow 51 t).const_mul (404 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2601 : ℝ))) |>.add_const 2500 using 1 <;>
    norm_num <;> ring

lemma capNormFiftyOneSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1020000 * t ^ 101 - 1050804 * t ^ 100 - 20604 * t ^ 50 - 2601 < 0 := by
  have hpow : t ^ 101 ≤ t ^ 100 := by
    rw [show 101 = 100 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 100]
  have h50 := pow_nonneg ht0 50
  have h100 := pow_nonneg ht0 100
  nlinarith

lemma strictAntiOn_capNormFiftyOneSign :
    StrictAntiOn capNormFiftyOneSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyOneSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftyOneSign t).deriv]
    exact capNormFiftyOneSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftyOneSign_endpoint_neg :
    capNormFiftyOneSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFiftyOneSign]

lemma hasDerivAt_capNormFiftyOne {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFiftyOne
      (2 * t ^ 49 * capNormFiftyOneSign t /
        ((1 + 2 * t ^ 51) ^ 2 * (1 + 2 * t ^ 50) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 51) (102 * t ^ 50) t := by
    convert ((hasDerivAt_pow 51 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 50) (100 * t ^ 49) t := by
    convert ((hasDerivAt_pow 50 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 51 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 50 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (51 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (50 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFiftyOne
  refine h.congr_deriv ?_
  unfold capNormFiftyOneSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFiftyOne_Icc :
    StrictAntiOn capNormFiftyOne (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyOne (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFiftyOne ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFiftyOneSign t < 0 :=
      (strictAntiOn_capNormFiftyOneSign hleft hmem ht.1).trans
        capNormFiftyOneSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 51 := by positivity
    have hB : 0 < 1 + 2 * t ^ 50 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 49) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFiftyOne_endpoint_le_complementCap :
    capNormFiftyOne (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFiftyOne]

lemma capNormFiftyOne_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFiftyOne t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 51 := by positivity
  have hB : 0 < 1 + 2 * t ^ 50 := by positivity
  have hg : capNormFiftyOne t =
      (1 + 102 * t ^ 50 - 100 * t ^ 51) /
        ((1 + 2 * t ^ 51) * (1 + 2 * t ^ 50)) := by
    unfold capNormFiftyOne
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 51 + 51 * t - 50 := by
    nlinarith [pow_nonneg ht0 51]
  have hfactor : (1 + 2 * t ^ 51) * (1 + 2 * t ^ 50) -
      (1 + 102 * t ^ 50 - 100 * t ^ 51) =
      2 * t ^ 50 * (2 * t ^ 51 + 51 * t - 50) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 51) * (1 + 2 * t ^ 50) -
      (1 + 102 * t ^ 50 - 100 * t ^ 51) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFiftyOne_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFiftyOne t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFiftyOne_Icc.antitoneOn hleft hmem ht).trans
      capNormFiftyOne_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFiftyOne_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyOnePos : 1 ≤ fiftyOnePos := by
  norm_num [fiftyOnePos, fiftyOneCap, maximumUpperFiftyOne]

lemma complementCap_le_fiftyOnePos : 2909 / 2500 ≤ fiftyOnePos := by
  norm_num [fiftyOnePos, fiftyOneCap, maximumUpperFiftyOne]

lemma one_add_negFiftyOne_le_fiftyOnePos : 1 + 17 / 125 ≤ fiftyOnePos := by
  norm_num [fiftyOnePos, fiftyOneCap, maximumUpperFiftyOne]

lemma capNormFiftyOne_le_fiftyOnePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFiftyOne t ≤ fiftyOnePos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFiftyOne 0 = 1 := by norm_num [capNormFiftyOne]
      rw [h0]
      exact one_le_fiftyOnePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFiftyOne_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFiftyOne (1 / t) ≤ fFiftyOne r₀ := hmax hmem
      rw [fFiftyOne_inv_eq_capNormFiftyOne htpos] at hle
      have hup' : fFiftyOne r₀ ≤ fiftyOneCap := by simpa [fiftyOneCap] using hup
      dsimp [fiftyOnePos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFiftyOne_le_complementCap hlarge).trans complementCap_le_fiftyOnePos


lemma power_mean_fiftyOne_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 50 + v ^ 50) ^ 51 ≤ 2 * (u ^ 51 + v ^ 51) ^ 50 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 50, v ^ 50]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (51 : ℝ) / 50) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 50) ^ ((51 : ℝ) / 50) = u ^ 51 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 50) ^ ((51 : ℝ) / 50) = v ^ 51 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 50 + 1 / 2 * v ^ 50
  let B : ℝ := 1 / 2 * u ^ 51 + 1 / 2 * v ^ 51
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((51 : ℝ) / 50) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 50
  have hleft : (A ^ ((51 : ℝ) / 50)) ^ (50 : ℕ) = A ^ (51 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 50 + 1 / 2 * v ^ 50 = (u ^ 50 + v ^ 50) / 2 by ring,
    show 1 / 2 * u ^ 51 + 1 / 2 * v ^ 51 = (u ^ 51 + v ^ 51) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fiftyOne_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 51 q a =
      51 / (∑ b ∈ t, (q a / q b) ^ 51) -
        50 / (∑ b ∈ t, (q a / q b) ^ 50) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-50 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-51 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 50 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 51 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-50 : ℝ) = ((q b) ^ 50)⁻¹ := by
    rw [show (-50 : ℝ) = -((50 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-51 : ℝ) = ((q b) ^ 51)⁻¹ := by
    rw [show (-51 : ℝ) = -((51 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 50) =
      q a ^ 50 * ∑ b ∈ t, q b ^ (-50 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 50) = ∑ b ∈ t, q a ^ 50 * ((q b) ^ 50)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 50 * ∑ b ∈ t, ((q b) ^ 50)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 50 * ∑ b ∈ t, q b ^ (-50 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 51) =
      q a ^ 51 * ∑ b ∈ t, q b ^ (-51 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 51) = ∑ b ∈ t, q a ^ 51 * ((q b) ^ 51)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 51 * ∑ b ∈ t, ((q b) ^ 51)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 51 * ∑ b ∈ t, q b ^ (-51 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fiftyOne coefficient using only the other entries' ratios. -/
lemma menuCoeff_fiftyOne_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 51 q a =
      51 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51) -
        50 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 50) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 50) =
          (q a / q a) ^ 50 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 50) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 51) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 51) =
          (q a / q a) ^ 51 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 51) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fiftyOne_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fiftyOne coefficient on at most three actions is at most
`fiftyOnePos`. -/
lemma menuCoeff_fiftyOne_le_fiftyOnePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 51 q a ≤ fiftyOnePos := by
  classical
  rw [menuCoeff_fiftyOne_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFiftyOne] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 50) (c := fiftyOnePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fiftyOne_two hu hv)
      (fun u hu => by simpa [capNormFiftyOne] using capNormFiftyOne_le_fiftyOnePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-50 : ℝ)) / (∑ a ∈ t, q a ^ (-51 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-51 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-51 : ℝ) ≤ q a ^ (-50 : ℝ) := by
    intro a ha
    rw [show (-50 : ℝ) = 1 + (-51) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fiftyOne_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 51 q a =
      (q a ^ (-51 : ℝ) / (∑ b ∈ t, q b ^ (-51 : ℝ))) *
        (51 - 50 * q a / ((∑ b ∈ t, q b ^ (-50 : ℝ)) /
          (∑ b ∈ t, q b ^ (-51 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-50 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-51 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-50 : ℝ) = q a * q a ^ (-51 : ℝ) := by
    rw [show (-50 : ℝ) = 1 + (-51) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (51/50)^2`. -/
lemma bernoulliFiftyOne_left_identity (x : ℝ) :
    (50 / 51 : ℝ) ^ 101 * ((51 / 50 : ℝ) ^ 2) ^ 51 *
      (1 + 51 * (x / ((51 / 50 : ℝ) ^ 2) - 1)) = 50 * x - 51 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFiftyOne_right_identity (x : ℝ) :
    (50 / 51 : ℝ) ^ 101 * ((51 / 50 : ℝ) ^ 2) ^ 51 *
      (x / ((51 / 50 : ℝ) ^ 2)) ^ 51 =
    (50 / 51 : ℝ) ^ 101 * x ^ 51 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fiftyOne_mul_le {x : ℝ} (hx : 51 / 50 ≤ x) :
    x ^ (-51 : ℝ) * (50 * x - 51) ≤ (50 / 51 : ℝ) ^ 101 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-51 : ℝ) = (x ^ (51 : ℕ))⁻¹ := by
    rw [show (-51 : ℝ) = -((51 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (51 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((51 / 50 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((51 / 50 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 51
  have hM : 0 ≤ (50 / 51 : ℝ) ^ 101 * ((51 / 50 : ℝ) ^ 2) ^ 51 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFiftyOne_left_identity, bernoulliFiftyOne_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fiftyOne_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 51 q a ≤ (50 / 51) ^ 101 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-50 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-51 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-51 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 51 q a =
      (q a ^ (-51 : ℝ) / Z₁₁) * (51 - 50 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fiftyOne_eq_ratio ht hq ha
  have hM : 0 ≤ (50 / 51 : ℝ) ^ 101 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 51 q a
  · linarith
  have hcneg : menuCoeff t 51 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-51 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 51 - 50 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-51 : ℝ) / Z₁₁) * (51 - 50 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (51 : ℝ) / 50 < q a / μ := by
    have h1 : 51 < (50 * q a) / μ := by linarith [hbracket]
    have h2 : 51 * μ < 50 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 51 / 50 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-51 : ℝ) = q a₀ ^ (-51 : ℝ) * x ^ (-51 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-51 : ℝ) / Z₁₁ ≤ x ^ (-51 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-51 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 50 * q a / q a₀ - 51 = 50 * x - 51 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-51 : ℝ) / Z₁₁) * (51 - 50 * q a / μ)) =
        (q a ^ (-51 : ℝ) / Z₁₁) * (50 * q a / μ - 51) := by ring
    _ ≤ (q a ^ (-51 : ℝ) / Z₁₁) * (50 * q a / q a₀ - 51) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 50 * q a / μ = 50 * (q a / μ) := by ring
      have h2q0 : 50 * q a / q a₀ = 50 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-51 : ℝ) / Z₁₁) * (50 * x - 51) := by rw [hfactor]
    _ ≤ x ^ (-51 : ℝ) * (50 * x - 51) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (50 / 51) ^ 101 := rpow_neg_fiftyOne_mul_le hx

lemma neg_fiftyOne_constant_le_17_125 : (50 / 51 : ℝ) ^ 101 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fiftyOne_le_fiftyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 51 q a|) ≤ fiftyOneCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyOnePos - 1 = fiftyOneCap := by
    dsimp [fiftyOnePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 51 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyOnePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fiftyOne_le_fiftyOnePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fiftyOne_le ht hq ha₀ hmin ha).trans
      neg_fiftyOne_constant_le_17_125)
    one_le_fiftyOnePos one_add_negFiftyOne_le_fiftyOnePos

lemma menuMeanBound_fin_three_fiftyOne_fiftyOneCap :
    MenuMeanBound (Fin 3) 3 51 fiftyOneCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyOne_le_fiftyOneCap ht hcard hq

lemma universalMenuBound_three_fiftyOne_fiftyOneCap :
    UniversalMenuBound 3 51 fiftyOneCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyOne_le_fiftyOneCap ht hcard hq

lemma sharpMenuConstant_three_fiftyOne_le_fiftyOneCap :
    sharpMenuConstant 3 51 ≤ fiftyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fiftyOne_fiftyOneCap

noncomputable def fiftyOneRationalWitnessValue : ℝ := fFiftyOne maximizerUpperFiftyOne

lemma sum_abs_menuCoeff_fiftyOne_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 51
      (witnessQ maximizerUpperFiftyOne) a|) = fiftyOneRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fiftyOne_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFiftyOne] : 21 / 20 ≤ maximizerUpperFiftyOne)]
  rfl

lemma fiftyOneRationalWitnessValue_le_sharpMenuConstant :
    fiftyOneRationalWitnessValue ≤ sharpMenuConstant 3 51 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 51) (c := fiftyOneRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFiftyOne)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFiftyOne]) i)
    sum_abs_menuCoeff_fiftyOne_twoLevel_maximizerUpper

lemma fiftyOneWitnessValue_le_fiftyOneRationalWitnessValue :
    fiftyOneWitnessValue ≤ fiftyOneRationalWitnessValue := by
  norm_num [fiftyOneWitnessValue, maximumLowerFiftyOne, fiftyOneRationalWitnessValue,
    fFiftyOne, fFiftyOneNum, fFiftyOneDen, maximizerUpperFiftyOne]

lemma fiftyOneWitnessValue_le_sharpMenuConstant :
    fiftyOneWitnessValue ≤ sharpMenuConstant 3 51 :=
  fiftyOneWitnessValue_le_fiftyOneRationalWitnessValue.trans
    fiftyOneRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fiftyOne_bracket_fiftyOneCap :
    fiftyOneWitnessValue ≤ sharpMenuConstant 3 51 ∧
      sharpMenuConstant 3 51 ≤ fiftyOneCap :=
  ⟨fiftyOneWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fiftyOne_le_fiftyOneCap⟩

lemma fiftyOneCap_bracket_width :
    fiftyOneCap - fiftyOneWitnessValue =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyOneCap, fiftyOneWitnessValue, maximumUpperFiftyOne, maximumLowerFiftyOne]

lemma fiftyOneCap_bracket_width_lt :
    fiftyOneCap - fiftyOneWitnessValue <
      1 / 10000000000000000000000000000000000000000000000000000 := by
  rw [fiftyOneCap_bracket_width]
  norm_num

lemma fiftyOneCap_eq_explicit :
    fiftyOneCap = 1327295945077820571243415105859007925838452277377682900 / 1000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyOnePos_eq_explicit :
    fiftyOnePos = 2327295945077820571243415105859007925838452277377682900 / 2000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyOnePos, fiftyOneCap, maximumUpperFiftyOne]

lemma fiftyOneCap_lt_four_thirds : fiftyOneCap < 4 / 3 := by
  norm_num [fiftyOneCap, maximumUpperFiftyOne]

lemma sharpMenuConstant_three_fiftyOne_lt_four_thirds :
    sharpMenuConstant 3 51 < 4 / 3 :=
  sharpMenuConstant_three_fiftyOne_le_fiftyOneCap.trans_lt fiftyOneCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fiftyOne_explicit :
    MenuMeanBound (Fin 3) 3 51
      (1327295945077820571243415105859007925838452277377682900 / 1000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fiftyOne_le_fiftyOneCap (A := Fin 3) ht hcard hq
  norm_num [fiftyOneCap, maximumUpperFiftyOne] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fiftyOne_bracket_explicit :
    (1327295945077820571243415105859007925838452277377682899 / 1000000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 51 ∧
      sharpMenuConstant 3 51 ≤
        1327295945077820571243415105859007925838452277377682900 / 1000000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyOneWitnessValue, fiftyOneCap, maximumLowerFiftyOne, maximumUpperFiftyOne] using
    sharpMenuConstant_three_fiftyOne_bracket_fiftyOneCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyOneM6

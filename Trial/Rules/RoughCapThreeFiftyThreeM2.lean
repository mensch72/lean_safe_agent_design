import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty-three: two-level scalar classification

The critical point is approximately
`1.051866749829610041765618778035636168581019451133647688423880475160941089766168096122956087749329845`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^56`, strictly below `1/10^54`.  The negative
coefficient bound is certified by `(52/53)^105 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`132729841453963382684885698183854836697127986357116094672/100000000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyThreeNum (r : ℝ) : ℝ :=
  r ^ 105 + 210 * r ^ 53 - 210 * r ^ 52 - 4

noncomputable def fFiftyThreeDen (r : ℝ) : ℝ := (r ^ 53 + 2) * (r ^ 52 + 2)

noncomputable def fFiftyThree (r : ℝ) : ℝ := fFiftyThreeNum r / fFiftyThreeDen r

noncomputable def critFiftyThree (r : ℝ) : ℝ :=
  2704 * r ^ 106 - 2809 * r ^ 105 - 420 * r ^ 53 - 11236 * r + 10816

noncomputable def critFiftyThreeDeriv (r : ℝ) : ℝ :=
  286624 * r ^ 105 - 294945 * r ^ 104 - 22260 * r ^ 52 - 11236

noncomputable def capNormFiftyThree (t : ℝ) : ℝ :=
  53 / (1 + 2 * t ^ 53) - 52 / (1 + 2 * t ^ 52)

lemma menuCoeff_fiftyThree_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 53 (witnessQ r) a =
      if a = 0 then
        r ^ 52 * (r ^ 53 + 106 * r - 104) / ((r ^ 53 + 2) * (r ^ 52 + 2))
      else
        (-52 * r ^ 53 + 53 * r ^ 52 + 2) / ((r ^ 53 + 2) * (r ^ 52 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyThreeDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFiftyThreeDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 52 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 52).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 52)
  have hlin : (6010 : ℝ) ≤ 286624 * r - 294945 := by linarith
  have hp0 : 0 ≤ r ^ 52 := pow_nonneg hr0 52
  have hp2 : 0 ≤ (r ^ 52) ^ 2 := sq_nonneg _
  have hstep1 : (6010 : ℝ) * (r ^ 52) ^ 2 ≤
      (286624 * r - 294945) * (r ^ 52) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (12 : ℝ) * r ^ 52 ≤ (r ^ 52) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h50 hp0
  have hstep2 : (6010 * 12 : ℝ) * r ^ 52 ≤ (6010 : ℝ) * (r ^ 52) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyThreeDeriv r =
      (286624 * r - 294945) * (r ^ 52) ^ 2 - 22260 * r ^ 52 - 11236 := by
    unfold critFiftyThreeDeriv
    ring
  have hlow : (49860 : ℝ) * r ^ 52 - 11236 ≤ critFiftyThreeDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h50]


lemma fiftyThree_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -52 * r ^ 53 + 53 * r ^ 52 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 52 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 52).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 52)
  have hlin : (1 : ℝ) ≤ 52 * r - 53 := by linarith
  have hprod : (12 : ℝ) * 1 ≤ r ^ 52 * (52 * r - 53) :=
    mul_le_mul h50 hlin (by norm_num) (pow_nonneg hrpos.le 52)
  have hfactor : -52 * r ^ 53 + 53 * r ^ 52 + 2 =
      2 - r ^ 52 * (52 * r - 53) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyThreeDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyThreeDen r := by
  unfold fFiftyThreeDen
  positivity

lemma fFiftyThree_inv_eq_capNormFiftyThree {t : ℝ} (ht : 0 < t) :
    fFiftyThree (1 / t) = 2 * capNormFiftyThree t - 1 := by
  unfold fFiftyThree fFiftyThreeNum fFiftyThreeDen capNormFiftyThree
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-fiftyThree absolute coefficient sum is `fFiftyThree`. -/
lemma sum_abs_menuCoeff_fiftyThree_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 53
      (witnessQ r) a|) = fFiftyThree r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 53 + 2) * (r ^ 52 + 2) := by positivity
  have hc0num : 0 < r ^ 52 * (r ^ 53 + 106 * r - 104) := by
    apply mul_pos (pow_pos hrpos 52)
    nlinarith [pow_pos hrpos 53, hr]
  have hc0 : 0 < r ^ 52 * (r ^ 53 + 106 * r - 104) /
      ((r ^ 53 + 2) * (r ^ 52 + 2)) := div_pos hc0num hD
  have hcrnum : -52 * r ^ 53 + 53 * r ^ 52 + 2 < 0 :=
    fiftyThree_negative_numerator_neg hr
  have hcr : (-(52 * r ^ 53) + 53 * r ^ 52 + 2) /
      ((r ^ 53 + 2) * (r ^ 52 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fiftyThree_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFiftyThree fFiftyThreeNum fFiftyThreeDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyThreeNum (r : ℝ) :
    HasDerivAt fFiftyThreeNum (105 * r ^ 104 + 11130 * r ^ 52 - 10920 * r ^ 51) r := by
  unfold fFiftyThreeNum
  convert (((hasDerivAt_pow 105 r).add ((hasDerivAt_pow 53 r).const_mul (210 : ℝ))).sub
    ((hasDerivAt_pow 52 r).const_mul (210 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFiftyThree {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFiftyThree
      (-4 * r ^ 51 * critFiftyThree r / ((r ^ 53 + 2) ^ 2 * (r ^ 52 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyThreeNum (105 * r ^ 104 + 11130 * r ^ 52 - 10920 * r ^ 51) r :=
    hasDerivAt_fFiftyThreeNum r
  have hD : HasDerivAt fFiftyThreeDen
      ((53 * r ^ 52) * (r ^ 52 + 2) + (r ^ 53 + 2) * (52 * r ^ 51)) r := by
    unfold fFiftyThreeDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 53 + 2) (53 * r ^ 52) r := by
      simpa using (hasDerivAt_pow 53 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 52 + 2) (52 * r ^ 51) r := by
      simpa using (hasDerivAt_pow 52 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyThreeDen r ≠ 0 := (fFiftyThreeDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFiftyThree
  refine h.congr_deriv ?_
  unfold critFiftyThree fFiftyThreeNum fFiftyThreeDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFiftyThree (r : ℝ) :
    HasDerivAt critFiftyThree (critFiftyThreeDeriv r) r := by
  unfold critFiftyThree critFiftyThreeDeriv
  convert (((((hasDerivAt_pow 106 r).const_mul (2704 : ℝ)).sub
    ((hasDerivAt_pow 105 r).const_mul (2809 : ℝ))).sub
    ((hasDerivAt_pow 53 r).const_mul (420 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (11236 : ℝ))) |>.add_const 10816 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFiftyThree : StrictMonoOn critFiftyThree (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFiftyThree r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFiftyThree r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFiftyThreeDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFiftyThree : ℝ :=
  1051866749829610041765618778035636168581019451133647688423880 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFiftyThree : ℝ :=
  1051866749829610041765618778035636168581019451133647688423881 / 1000000000000000000000000000000000000000000000000000000000000

lemma cutoff_lt_maximizerLowerFiftyThree : (21 / 20 : ℝ) < maximizerLowerFiftyThree := by
  norm_num [maximizerLowerFiftyThree]

lemma maximizerFiftyThree_interval_width :
    maximizerUpperFiftyThree - maximizerLowerFiftyThree =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiftyThree, maximizerLowerFiftyThree]

lemma maximizerUpperFiftyThree_lt_53_50 :
    maximizerUpperFiftyThree < 53 / 50 := by
  norm_num [maximizerUpperFiftyThree]

lemma critFiftyThree_lower_neg : critFiftyThree maximizerLowerFiftyThree < 0 := by
  norm_num [critFiftyThree, maximizerLowerFiftyThree]

lemma critFiftyThree_upper_pos : 0 < critFiftyThree maximizerUpperFiftyThree := by
  norm_num [critFiftyThree, maximizerUpperFiftyThree]

lemma exists_critFiftyThree_root :
    ∃ r ∈ Ioo maximizerLowerFiftyThree maximizerUpperFiftyThree, critFiftyThree r = 0 := by
  have hcont : ContinuousOn critFiftyThree
      (Icc maximizerLowerFiftyThree maximizerUpperFiftyThree) := by
    unfold critFiftyThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiftyThree maximizerLowerFiftyThree)
      (critFiftyThree maximizerUpperFiftyThree) := by
    constructor
    · exact critFiftyThree_lower_neg.le
    · exact critFiftyThree_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFiftyThree, maximizerUpperFiftyThree] :
      maximizerLowerFiftyThree ≤ maximizerUpperFiftyThree) hcont hzero
  have hrlow : r ≠ maximizerLowerFiftyThree := by
    intro h
    subst r
    exact (ne_of_lt critFiftyThree_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFiftyThree := by
    intro h
    subst r
    exact (ne_of_gt critFiftyThree_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFiftyThree_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyThree r₀ = 0) : critFiftyThree r < 0 := by
  have hlt := strictMonoOn_critFiftyThree hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFiftyThree_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyThree r₀ = 0) : 0 < critFiftyThree r := by
  have hlt := strictMonoOn_critFiftyThree hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFiftyThree_Ici : ContinuousOn fFiftyThree (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFiftyThree (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFiftyThree_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyThree r₀ = 0) : 0 < deriv fFiftyThree r := by
  rw [(hasDerivAt_fFiftyThree (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 51 * critFiftyThree r := by
    have hpos : 0 < (4 * r ^ 51) * (-critFiftyThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFiftyThree_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyThree r₀ = 0) : deriv fFiftyThree r < 0 := by
  rw [(hasDerivAt_fFiftyThree (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 51 * critFiftyThree r < 0 := by
    have hpos : 0 < (4 * r ^ 51) * critFiftyThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFiftyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyThree maximizerUpperFiftyThree,
      critFiftyThree r₀ = 0 ∧
      IsMaxOn fFiftyThree (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyThree r < fFiftyThree r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyThree_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFiftyThree := by
      norm_num [maximizerLowerFiftyThree]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFiftyThree (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFiftyThree_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFiftyThree_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFiftyThree (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFiftyThree_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFiftyThree_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFiftyThreeNum (r : ℝ) : ℝ :=
  105 * r ^ 53 + 11130 * r - 10920

noncomputable def criticalValueFiftyThreeDen (r : ℝ) : ℝ :=
  105 * r ^ 53 + 106 * r + 104

noncomputable def criticalValueFiftyThree (r : ℝ) : ℝ :=
  criticalValueFiftyThreeNum r / criticalValueFiftyThreeDen r

lemma criticalValueFiftyThreeDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyThreeDen r := by
  unfold criticalValueFiftyThreeDen
  positivity

lemma fFiftyThree_eq_criticalValueFiftyThree_of_critFiftyThree_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiftyThree r = 0) : fFiftyThree r = criticalValueFiftyThree r := by
  have hD : 0 < fFiftyThreeDen r := fFiftyThreeDen_pos hr
  have hB : 0 < criticalValueFiftyThreeDen r := criticalValueFiftyThreeDen_pos hr.le
  change fFiftyThreeNum r / fFiftyThreeDen r = criticalValueFiftyThreeNum r / criticalValueFiftyThreeDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyThreeNum r * criticalValueFiftyThreeDen r -
      criticalValueFiftyThreeNum r * fFiftyThreeDen r = 4 * critFiftyThree r := by
    unfold fFiftyThreeNum fFiftyThreeDen criticalValueFiftyThreeNum criticalValueFiftyThreeDen critFiftyThree
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyThreeNum (r : ℝ) :
    HasDerivAt criticalValueFiftyThreeNum (5565 * r ^ 52 + 11130) r := by
  unfold criticalValueFiftyThreeNum
  convert (((hasDerivAt_pow 53 r).const_mul (105 : ℝ)).add
    ((hasDerivAt_id r).const_mul (11130 : ℝ))) |>.sub_const 10920 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyThreeDen (r : ℝ) :
    HasDerivAt criticalValueFiftyThreeDen (5565 * r ^ 52 + 106) r := by
  unfold criticalValueFiftyThreeDen
  convert (((hasDerivAt_pow 53 r).const_mul (105 : ℝ)).add
    ((hasDerivAt_id r).const_mul (106 : ℝ))) |>.add_const 104 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyThree {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFiftyThree
      (1157520 * (-52 * r ^ 53 + 53 * r ^ 52 + 2) / (criticalValueFiftyThreeDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyThreeNum (5565 * r ^ 52 + 11130) r :=
    hasDerivAt_criticalValueFiftyThreeNum r
  have hD : HasDerivAt criticalValueFiftyThreeDen (5565 * r ^ 52 + 106) r :=
    hasDerivAt_criticalValueFiftyThreeDen r
  have hne : criticalValueFiftyThreeDen r ≠ 0 := (criticalValueFiftyThreeDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFiftyThree
  refine h.congr_deriv ?_
  have hB : 0 < 105 * r ^ 53 + 106 * r + 104 := by positivity
  unfold criticalValueFiftyThreeNum criticalValueFiftyThreeDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFiftyThree :
    StrictAntiOn criticalValueFiftyThree (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFiftyThree (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFiftyThree hr0).deriv]
    have hnum : 1157520 * (-52 * r ^ 53 + 53 * r ^ 52 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fiftyThree_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyThreeDen_pos hr0))


noncomputable def maximumLowerFiftyThree : ℝ :=
  132729841453963382684885698183854836697127986357116094671 / 100000000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFiftyThree : ℝ :=
  132729841453963382684885698183854836697127986357116094672 / 100000000000000000000000000000000000000000000000000000000
noncomputable def fiftyThreeWitnessValue : ℝ :=
  132729841453963382684885698183854836697127986357116094671 / 100000000000000000000000000000000000000000000000000000000
noncomputable def fiftyThreeCap : ℝ := maximumUpperFiftyThree
noncomputable def fiftyThreePos : ℝ := (fiftyThreeCap + 1) / 2

lemma maximumLowerFiftyThree_le_criticalValueFiftyThree_upper :
    maximumLowerFiftyThree ≤ criticalValueFiftyThree maximizerUpperFiftyThree := by
  norm_num [maximumLowerFiftyThree, criticalValueFiftyThree, criticalValueFiftyThreeNum,
    criticalValueFiftyThreeDen, maximizerUpperFiftyThree]

lemma criticalValueFiftyThree_lower_le_maximumUpperFiftyThree :
    criticalValueFiftyThree maximizerLowerFiftyThree ≤ maximumUpperFiftyThree := by
  norm_num [maximumUpperFiftyThree, criticalValueFiftyThree, criticalValueFiftyThreeNum,
    criticalValueFiftyThreeDen, maximizerLowerFiftyThree]

lemma fFiftyThree_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFiftyThree maximizerUpperFiftyThree)
    (hroot : critFiftyThree r₀ = 0) :
    maximumLowerFiftyThree ≤ fFiftyThree r₀ ∧ fFiftyThree r₀ ≤ maximumUpperFiftyThree := by
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyThree := by
    norm_num [maximizerLowerFiftyThree]
  have hUdom : 21 / 20 ≤ maximizerUpperFiftyThree := by
    norm_num [maximizerUpperFiftyThree]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFiftyThree_eq_criticalValueFiftyThree_of_critFiftyThree_eq_zero hrpos hroot
  have hlower : criticalValueFiftyThree maximizerUpperFiftyThree ≤ fFiftyThree r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyThree hrdom hUdom hr₀.2).le
  have hupper : fFiftyThree r₀ ≤ criticalValueFiftyThree maximizerLowerFiftyThree := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyThree hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFiftyThree_le_criticalValueFiftyThree_upper.trans hlower,
    hupper.trans criticalValueFiftyThree_lower_le_maximumUpperFiftyThree⟩

theorem exists_twoLevelFiftyThree_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyThree maximizerUpperFiftyThree,
      critFiftyThree r₀ = 0 ∧
      IsMaxOn fFiftyThree (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyThree r < fFiftyThree r₀) ∧
      maximumLowerFiftyThree ≤ fFiftyThree r₀ ∧ fFiftyThree r₀ ≤ maximumUpperFiftyThree := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFiftyThree_unique_maximizer
  have hbounds := fFiftyThree_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFiftyThree_value_width :
    maximumUpperFiftyThree - maximumLowerFiftyThree =
      1 / 100000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFiftyThree, maximumLowerFiftyThree]

lemma fFiftyThree_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFiftyThree r ≤ sharpMenuConstant 3 53 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 53) (c := fFiftyThree r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fiftyThree_twoLevel_of_cutoff_le hr)

lemma maximumLowerFiftyThree_le_sharpMenuConstant :
    maximumLowerFiftyThree ≤ sharpMenuConstant 3 53 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyThree_root
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyThree := by
    norm_num [maximizerLowerFiftyThree]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFiftyThree_maximizer_value_bounds hr₀ hroot).1.trans
    (fFiftyThree_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftyThreeSign (t : ℝ) : ℝ :=
  10816 * t ^ 106 - 11236 * t ^ 105 - 420 * t ^ 53 - 2809 * t + 2704

lemma hasDerivAt_capNormFiftyThreeSign (t : ℝ) :
    HasDerivAt capNormFiftyThreeSign
      (1146496 * t ^ 105 - 1179780 * t ^ 104 - 22260 * t ^ 52 - 2809) t := by
  unfold capNormFiftyThreeSign
  convert (((((hasDerivAt_pow 106 t).const_mul (10816 : ℝ)).sub
    ((hasDerivAt_pow 105 t).const_mul (11236 : ℝ))).sub
    ((hasDerivAt_pow 53 t).const_mul (420 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2809 : ℝ))) |>.add_const 2704 using 1 <;>
    norm_num <;> ring

lemma capNormFiftyThreeSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1146496 * t ^ 105 - 1179780 * t ^ 104 - 22260 * t ^ 52 - 2809 < 0 := by
  have hpow : t ^ 105 ≤ t ^ 104 := by
    rw [show 105 = 104 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 104]
  have h50 := pow_nonneg ht0 52
  have h100 := pow_nonneg ht0 104
  nlinarith

lemma strictAntiOn_capNormFiftyThreeSign :
    StrictAntiOn capNormFiftyThreeSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyThreeSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftyThreeSign t).deriv]
    exact capNormFiftyThreeSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftyThreeSign_endpoint_neg :
    capNormFiftyThreeSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFiftyThreeSign]

lemma hasDerivAt_capNormFiftyThree {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFiftyThree
      (2 * t ^ 51 * capNormFiftyThreeSign t /
        ((1 + 2 * t ^ 53) ^ 2 * (1 + 2 * t ^ 52) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 53) (106 * t ^ 52) t := by
    convert ((hasDerivAt_pow 53 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 52) (104 * t ^ 51) t := by
    convert ((hasDerivAt_pow 52 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 53 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 52 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (53 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (52 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFiftyThree
  refine h.congr_deriv ?_
  unfold capNormFiftyThreeSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFiftyThree_Icc :
    StrictAntiOn capNormFiftyThree (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyThree (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFiftyThree ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFiftyThreeSign t < 0 :=
      (strictAntiOn_capNormFiftyThreeSign hleft hmem ht.1).trans
        capNormFiftyThreeSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 53 := by positivity
    have hB : 0 < 1 + 2 * t ^ 52 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 51) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFiftyThree_endpoint_le_complementCap :
    capNormFiftyThree (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFiftyThree]

lemma capNormFiftyThree_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFiftyThree t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 53 := by positivity
  have hB : 0 < 1 + 2 * t ^ 52 := by positivity
  have hg : capNormFiftyThree t =
      (1 + 106 * t ^ 52 - 104 * t ^ 53) /
        ((1 + 2 * t ^ 53) * (1 + 2 * t ^ 52)) := by
    unfold capNormFiftyThree
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 53 + 53 * t - 52 := by
    nlinarith [pow_nonneg ht0 53]
  have hfactor : (1 + 2 * t ^ 53) * (1 + 2 * t ^ 52) -
      (1 + 106 * t ^ 52 - 104 * t ^ 53) =
      2 * t ^ 52 * (2 * t ^ 53 + 53 * t - 52) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 53) * (1 + 2 * t ^ 52) -
      (1 + 106 * t ^ 52 - 104 * t ^ 53) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFiftyThree_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFiftyThree t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFiftyThree_Icc.antitoneOn hleft hmem ht).trans
      capNormFiftyThree_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFiftyThree_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyThreePos : 1 ≤ fiftyThreePos := by
  norm_num [fiftyThreePos, fiftyThreeCap, maximumUpperFiftyThree]

lemma complementCap_le_fiftyThreePos : 2909 / 2500 ≤ fiftyThreePos := by
  norm_num [fiftyThreePos, fiftyThreeCap, maximumUpperFiftyThree]

lemma one_add_negFiftyThree_le_fiftyThreePos : 1 + 17 / 125 ≤ fiftyThreePos := by
  norm_num [fiftyThreePos, fiftyThreeCap, maximumUpperFiftyThree]

lemma capNormFiftyThree_le_fiftyThreePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFiftyThree t ≤ fiftyThreePos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFiftyThree 0 = 1 := by norm_num [capNormFiftyThree]
      rw [h0]
      exact one_le_fiftyThreePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFiftyThree_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFiftyThree (1 / t) ≤ fFiftyThree r₀ := hmax hmem
      rw [fFiftyThree_inv_eq_capNormFiftyThree htpos] at hle
      have hup' : fFiftyThree r₀ ≤ fiftyThreeCap := by simpa [fiftyThreeCap] using hup
      dsimp [fiftyThreePos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFiftyThree_le_complementCap hlarge).trans complementCap_le_fiftyThreePos


lemma power_mean_fiftyThree_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 52 + v ^ 52) ^ 53 ≤ 2 * (u ^ 53 + v ^ 53) ^ 52 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 52, v ^ 52]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (53 : ℝ) / 52) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 52) ^ ((53 : ℝ) / 52) = u ^ 53 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 52) ^ ((53 : ℝ) / 52) = v ^ 53 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 52 + 1 / 2 * v ^ 52
  let B : ℝ := 1 / 2 * u ^ 53 + 1 / 2 * v ^ 53
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((53 : ℝ) / 52) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 52
  have hleft : (A ^ ((53 : ℝ) / 52)) ^ (52 : ℕ) = A ^ (53 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 52 + 1 / 2 * v ^ 52 = (u ^ 52 + v ^ 52) / 2 by ring,
    show 1 / 2 * u ^ 53 + 1 / 2 * v ^ 53 = (u ^ 53 + v ^ 53) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fiftyThree_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 53 q a =
      53 / (∑ b ∈ t, (q a / q b) ^ 53) -
        52 / (∑ b ∈ t, (q a / q b) ^ 52) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-52 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-53 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 52 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 53 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-52 : ℝ) = ((q b) ^ 52)⁻¹ := by
    rw [show (-52 : ℝ) = -((52 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-53 : ℝ) = ((q b) ^ 53)⁻¹ := by
    rw [show (-53 : ℝ) = -((53 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 52) =
      q a ^ 52 * ∑ b ∈ t, q b ^ (-52 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 52) = ∑ b ∈ t, q a ^ 52 * ((q b) ^ 52)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 52 * ∑ b ∈ t, ((q b) ^ 52)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 52 * ∑ b ∈ t, q b ^ (-52 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 53) =
      q a ^ 53 * ∑ b ∈ t, q b ^ (-53 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 53) = ∑ b ∈ t, q a ^ 53 * ((q b) ^ 53)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 53 * ∑ b ∈ t, ((q b) ^ 53)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 53 * ∑ b ∈ t, q b ^ (-53 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fiftyThree coefficient using only the other entries' ratios. -/
lemma menuCoeff_fiftyThree_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 53 q a =
      53 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53) -
        52 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 52) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 52) =
          (q a / q a) ^ 52 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 52) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 53) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 53) =
          (q a / q a) ^ 53 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 53) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fiftyThree_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fiftyThree coefficient on at most three actions is at most
`fiftyThreePos`. -/
lemma menuCoeff_fiftyThree_le_fiftyThreePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 53 q a ≤ fiftyThreePos := by
  classical
  rw [menuCoeff_fiftyThree_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFiftyThree] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 52) (c := fiftyThreePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fiftyThree_two hu hv)
      (fun u hu => by simpa [capNormFiftyThree] using capNormFiftyThree_le_fiftyThreePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-52 : ℝ)) / (∑ a ∈ t, q a ^ (-53 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-53 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-53 : ℝ) ≤ q a ^ (-52 : ℝ) := by
    intro a ha
    rw [show (-52 : ℝ) = 1 + (-53) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fiftyThree_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 53 q a =
      (q a ^ (-53 : ℝ) / (∑ b ∈ t, q b ^ (-53 : ℝ))) *
        (53 - 52 * q a / ((∑ b ∈ t, q b ^ (-52 : ℝ)) /
          (∑ b ∈ t, q b ^ (-53 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-52 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-53 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-52 : ℝ) = q a * q a ^ (-53 : ℝ) := by
    rw [show (-52 : ℝ) = 1 + (-53) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (53/52)^2`. -/
lemma bernoulliFiftyThree_left_identity (x : ℝ) :
    (52 / 53 : ℝ) ^ 105 * ((53 / 52 : ℝ) ^ 2) ^ 53 *
      (1 + 53 * (x / ((53 / 52 : ℝ) ^ 2) - 1)) = 52 * x - 53 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFiftyThree_right_identity (x : ℝ) :
    (52 / 53 : ℝ) ^ 105 * ((53 / 52 : ℝ) ^ 2) ^ 53 *
      (x / ((53 / 52 : ℝ) ^ 2)) ^ 53 =
    (52 / 53 : ℝ) ^ 105 * x ^ 53 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fiftyThree_mul_le {x : ℝ} (hx : 53 / 52 ≤ x) :
    x ^ (-53 : ℝ) * (52 * x - 53) ≤ (52 / 53 : ℝ) ^ 105 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-53 : ℝ) = (x ^ (53 : ℕ))⁻¹ := by
    rw [show (-53 : ℝ) = -((53 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (53 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((53 / 52 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((53 / 52 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 53
  have hM : 0 ≤ (52 / 53 : ℝ) ^ 105 * ((53 / 52 : ℝ) ^ 2) ^ 53 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFiftyThree_left_identity, bernoulliFiftyThree_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fiftyThree_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 53 q a ≤ (52 / 53) ^ 105 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-52 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-53 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-53 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 53 q a =
      (q a ^ (-53 : ℝ) / Z₁₁) * (53 - 52 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fiftyThree_eq_ratio ht hq ha
  have hM : 0 ≤ (52 / 53 : ℝ) ^ 105 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 53 q a
  · linarith
  have hcneg : menuCoeff t 53 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-53 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 53 - 52 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-53 : ℝ) / Z₁₁) * (53 - 52 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (53 : ℝ) / 52 < q a / μ := by
    have h1 : 53 < (52 * q a) / μ := by linarith [hbracket]
    have h2 : 53 * μ < 52 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 53 / 52 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-53 : ℝ) = q a₀ ^ (-53 : ℝ) * x ^ (-53 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-53 : ℝ) / Z₁₁ ≤ x ^ (-53 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-53 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 52 * q a / q a₀ - 53 = 52 * x - 53 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-53 : ℝ) / Z₁₁) * (53 - 52 * q a / μ)) =
        (q a ^ (-53 : ℝ) / Z₁₁) * (52 * q a / μ - 53) := by ring
    _ ≤ (q a ^ (-53 : ℝ) / Z₁₁) * (52 * q a / q a₀ - 53) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 52 * q a / μ = 52 * (q a / μ) := by ring
      have h2q0 : 52 * q a / q a₀ = 52 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-53 : ℝ) / Z₁₁) * (52 * x - 53) := by rw [hfactor]
    _ ≤ x ^ (-53 : ℝ) * (52 * x - 53) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (52 / 53) ^ 105 := rpow_neg_fiftyThree_mul_le hx

lemma neg_fiftyThree_constant_le_17_125 : (52 / 53 : ℝ) ^ 105 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fiftyThree_le_fiftyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 53 q a|) ≤ fiftyThreeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyThreePos - 1 = fiftyThreeCap := by
    dsimp [fiftyThreePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 53 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyThreePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fiftyThree_le_fiftyThreePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fiftyThree_le ht hq ha₀ hmin ha).trans
      neg_fiftyThree_constant_le_17_125)
    one_le_fiftyThreePos one_add_negFiftyThree_le_fiftyThreePos

lemma menuMeanBound_fin_three_fiftyThree_fiftyThreeCap :
    MenuMeanBound (Fin 3) 3 53 fiftyThreeCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyThree_le_fiftyThreeCap ht hcard hq

lemma universalMenuBound_three_fiftyThree_fiftyThreeCap :
    UniversalMenuBound 3 53 fiftyThreeCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyThree_le_fiftyThreeCap ht hcard hq

lemma sharpMenuConstant_three_fiftyThree_le_fiftyThreeCap :
    sharpMenuConstant 3 53 ≤ fiftyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fiftyThree_fiftyThreeCap

noncomputable def fiftyThreeRationalWitnessValue : ℝ := fFiftyThree maximizerUpperFiftyThree

lemma sum_abs_menuCoeff_fiftyThree_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 53
      (witnessQ maximizerUpperFiftyThree) a|) = fiftyThreeRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fiftyThree_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFiftyThree] : 21 / 20 ≤ maximizerUpperFiftyThree)]
  rfl

lemma fiftyThreeRationalWitnessValue_le_sharpMenuConstant :
    fiftyThreeRationalWitnessValue ≤ sharpMenuConstant 3 53 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 53) (c := fiftyThreeRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFiftyThree)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFiftyThree]) i)
    sum_abs_menuCoeff_fiftyThree_twoLevel_maximizerUpper

lemma fiftyThreeWitnessValue_le_fiftyThreeRationalWitnessValue :
    fiftyThreeWitnessValue ≤ fiftyThreeRationalWitnessValue := by
  norm_num [fiftyThreeWitnessValue, maximumLowerFiftyThree, fiftyThreeRationalWitnessValue,
    fFiftyThree, fFiftyThreeNum, fFiftyThreeDen, maximizerUpperFiftyThree]

lemma fiftyThreeWitnessValue_le_sharpMenuConstant :
    fiftyThreeWitnessValue ≤ sharpMenuConstant 3 53 :=
  fiftyThreeWitnessValue_le_fiftyThreeRationalWitnessValue.trans
    fiftyThreeRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fiftyThree_bracket_fiftyThreeCap :
    fiftyThreeWitnessValue ≤ sharpMenuConstant 3 53 ∧
      sharpMenuConstant 3 53 ≤ fiftyThreeCap :=
  ⟨fiftyThreeWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fiftyThree_le_fiftyThreeCap⟩

lemma fiftyThreeCap_bracket_width :
    fiftyThreeCap - fiftyThreeWitnessValue =
      1 / 100000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyThreeCap, fiftyThreeWitnessValue, maximumUpperFiftyThree, maximumLowerFiftyThree]

lemma fiftyThreeCap_bracket_width_lt :
    fiftyThreeCap - fiftyThreeWitnessValue <
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  rw [fiftyThreeCap_bracket_width]
  norm_num

lemma fiftyThreeCap_eq_explicit :
    fiftyThreeCap = 132729841453963382684885698183854836697127986357116094672 / 100000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyThreePos_eq_explicit :
    fiftyThreePos = 232729841453963382684885698183854836697127986357116094672 / 200000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyThreePos, fiftyThreeCap, maximumUpperFiftyThree]

lemma fiftyThreeCap_lt_four_thirds : fiftyThreeCap < 4 / 3 := by
  norm_num [fiftyThreeCap, maximumUpperFiftyThree]

lemma sharpMenuConstant_three_fiftyThree_lt_four_thirds :
    sharpMenuConstant 3 53 < 4 / 3 :=
  sharpMenuConstant_three_fiftyThree_le_fiftyThreeCap.trans_lt fiftyThreeCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fiftyThree_explicit :
    MenuMeanBound (Fin 3) 3 53
      (132729841453963382684885698183854836697127986357116094672 / 100000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fiftyThree_le_fiftyThreeCap (A := Fin 3) ht hcard hq
  norm_num [fiftyThreeCap, maximumUpperFiftyThree] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fiftyThree_bracket_explicit :
    (132729841453963382684885698183854836697127986357116094671 / 100000000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 53 ∧
      sharpMenuConstant 3 53 ≤
        132729841453963382684885698183854836697127986357116094672 / 100000000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyThreeWitnessValue, fiftyThreeCap, maximumLowerFiftyThree, maximumUpperFiftyThree] using
    sharpMenuConstant_three_fiftyThree_bracket_fiftyThreeCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyThreeM2

import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-two: two-level scalar classification

The exponent-thirty-three maximizer lies in `[13/12, 3/2)`, so the classified domain is
`[13/12, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyThreeNum (r : ℝ) : ℝ :=
  r ^ 65 + 130 * r ^ 33 - 130 * r ^ 32 - 4

noncomputable def fThirtyThreeDen (r : ℝ) : ℝ := (r ^ 33 + 2) * (r ^ 32 + 2)

noncomputable def fThirtyThree (r : ℝ) : ℝ := fThirtyThreeNum r / fThirtyThreeDen r

noncomputable def critThirtyThree (r : ℝ) : ℝ :=
  1024 * r ^ 66 - 1089 * r ^ 65 - 260 * r ^ 33 - 4356 * r + 4096

noncomputable def critThirtyThreeDeriv (r : ℝ) : ℝ :=
  67584 * r ^ 65 - 70785 * r ^ 64 - 8580 * r ^ 32 - 4356

noncomputable def capNormThirtyThree (t : ℝ) : ℝ :=
  33 / (1 + 2 * t ^ 33) - 32 / (1 + 2 * t ^ 32)

lemma menuCoeff_thirtyThree_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 33 (witnessQ r) a =
      if a = 0 then
        r ^ 32 * (r ^ 33 + 66 * r - 64) / ((r ^ 33 + 2) * (r ^ 32 + 2))
      else
        (-32 * r ^ 33 + 33 * r ^ 32 + 2) / ((r ^ 33 + 2) * (r ^ 32 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyThreeDeriv_pos_of_thirteen_twelfths_le {r : ℝ} (hr : 13 / 12 ≤ r) :
    0 < critThirtyThreeDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h32 : (8 : ℝ) ≤ r ^ 32 :=
    (by norm_num : (8 : ℝ) ≤ (13 / 12 : ℝ) ^ 32).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 12) hr 32)
  have hlin : (2431 : ℝ) ≤ 67584 * r - 70785 := by linarith
  have h64 : (8 : ℝ) * r ^ 32 ≤ r ^ 64 := by
    calc
      (8 : ℝ) * r ^ 32 ≤ r ^ 32 * r ^ 32 :=
        mul_le_mul_of_nonneg_right h32 (pow_nonneg hr0 32)
      _ = r ^ 64 := by ring
  have hmul : (2431 : ℝ) * (8 * r ^ 32) ≤
      (67584 * r - 70785) * r ^ 64 := by
    apply mul_le_mul hlin h64
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 32)
    · linarith
  have hid : (67584 * r - 70785) * r ^ 64 =
      67584 * r ^ 65 - 70785 * r ^ 64 := by ring
  unfold critThirtyThreeDeriv
  rw [← hid]
  nlinarith [h32]



lemma thirtyThree_negative_numerator_neg {r : ℝ} (hr : 13 / 12 ≤ r) :
    -32 * r ^ 33 + 33 * r ^ 32 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h32 : (8 : ℝ) ≤ r ^ 32 :=
    (by norm_num : (8 : ℝ) ≤ (13 / 12 : ℝ) ^ 32).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 12) hr 32)
  have hlin : (5 / 3 : ℝ) ≤ 32 * r - 33 := by linarith
  have hprod : (8 : ℝ) * (5 / 3) ≤ r ^ 32 * (32 * r - 33) :=
    mul_le_mul h32 hlin (by norm_num) (by positivity)
  have hfactor : -32 * r ^ 33 + 33 * r ^ 32 + 2 =
      2 - r ^ 32 * (32 * r - 33) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyThreeDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyThreeDen r := by
  unfold fThirtyThreeDen
  positivity

lemma fThirtyThree_inv_eq_capNormThirtyThree {t : ℝ} (ht : 0 < t) :
    fThirtyThree (1 / t) = 2 * capNormThirtyThree t - 1 := by
  unfold fThirtyThree fThirtyThreeNum fThirtyThreeDen capNormThirtyThree
  field_simp [ht.ne']
  ring

/-- On `r ≥ 13/12`, the exponent-thirty-three absolute coefficient sum is `fThirtyThree`. -/
lemma sum_abs_menuCoeff_thirtyThree_twoLevel_of_thirteen_twelfths_le {r : ℝ}
    (hr : 13 / 12 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 33
      (witnessQ r) a|) = fThirtyThree r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 33 + 2) * (r ^ 32 + 2) := by positivity
  have hc0num : 0 < r ^ 32 * (r ^ 33 + 66 * r - 64) := by
    apply mul_pos (pow_pos hrpos 32)
    nlinarith [pow_pos hrpos 33]
  have hc0 : 0 < r ^ 32 * (r ^ 33 + 66 * r - 64) /
      ((r ^ 33 + 2) * (r ^ 32 + 2)) := div_pos hc0num hD
  have hcrnum : -32 * r ^ 33 + 33 * r ^ 32 + 2 < 0 :=
    thirtyThree_negative_numerator_neg hr
  have hcr : (-(32 * r ^ 33) + 33 * r ^ 32 + 2) /
      ((r ^ 33 + 2) * (r ^ 32 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyThree_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyThree fThirtyThreeNum fThirtyThreeDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyThreeNum (r : ℝ) :
    HasDerivAt fThirtyThreeNum (65 * r ^ 64 + 4290 * r ^ 32 - 4160 * r ^ 31) r := by
  unfold fThirtyThreeNum
  convert (((hasDerivAt_pow 65 r).add ((hasDerivAt_pow 33 r).const_mul (130 : ℝ))).sub
    ((hasDerivAt_pow 32 r).const_mul (130 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyThree {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyThree
      (-4 * r ^ 31 * critThirtyThree r / ((r ^ 33 + 2) ^ 2 * (r ^ 32 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyThreeNum (65 * r ^ 64 + 4290 * r ^ 32 - 4160 * r ^ 31) r :=
    hasDerivAt_fThirtyThreeNum r
  have hD : HasDerivAt fThirtyThreeDen
      ((33 * r ^ 32) * (r ^ 32 + 2) + (r ^ 33 + 2) * (32 * r ^ 31)) r := by
    unfold fThirtyThreeDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 33 + 2) (33 * r ^ 32) r := by
      simpa using (hasDerivAt_pow 33 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 32 + 2) (32 * r ^ 31) r := by
      simpa using (hasDerivAt_pow 32 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyThreeDen r ≠ 0 := (fThirtyThreeDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyThree
  refine h.congr_deriv ?_
  unfold critThirtyThree fThirtyThreeNum fThirtyThreeDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyThree (r : ℝ) :
    HasDerivAt critThirtyThree (critThirtyThreeDeriv r) r := by
  unfold critThirtyThree critThirtyThreeDeriv
  convert (((((hasDerivAt_pow 66 r).const_mul (1024 : ℝ)).sub
    ((hasDerivAt_pow 65 r).const_mul (1089 : ℝ))).sub
    ((hasDerivAt_pow 33 r).const_mul (260 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (4356 : ℝ))) |>.add_const 4096 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyThree : StrictMonoOn critThirtyThree (Set.Ici (13 / 12 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (13 / 12 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyThree r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyThree r).hasDerivWithinAt
  · intro r hr
    have hr' : 13 / 12 ≤ r := interior_subset hr
    exact critThirtyThreeDeriv_pos_of_thirteen_twelfths_le hr'


noncomputable def maximizerLowerThirtyThree : ℝ := 1085117448856550940 / 1000000000000000000
noncomputable def maximizerUpperThirtyThree : ℝ := 1085117448856550941 / 1000000000000000000

lemma maximizerThirtyThree_interval_width :
    maximizerUpperThirtyThree - maximizerLowerThirtyThree = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyThree, maximizerLowerThirtyThree]

lemma critThirtyThree_lower_neg : critThirtyThree maximizerLowerThirtyThree < 0 := by
  norm_num [critThirtyThree, maximizerLowerThirtyThree]

lemma critThirtyThree_upper_pos : 0 < critThirtyThree maximizerUpperThirtyThree := by
  norm_num [critThirtyThree, maximizerUpperThirtyThree]

lemma exists_critThirtyThree_root :
    ∃ r ∈ Ioo maximizerLowerThirtyThree maximizerUpperThirtyThree, critThirtyThree r = 0 := by
  have hcont : ContinuousOn critThirtyThree
      (Icc maximizerLowerThirtyThree maximizerUpperThirtyThree) := by
    unfold critThirtyThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyThree maximizerLowerThirtyThree)
      (critThirtyThree maximizerUpperThirtyThree) := by
    constructor
    · exact critThirtyThree_lower_neg.le
    · exact critThirtyThree_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyThree, maximizerUpperThirtyThree] :
      maximizerLowerThirtyThree ≤ maximizerUpperThirtyThree) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyThree := by
    intro h
    subst r
    exact (ne_of_lt critThirtyThree_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyThree := by
    intro h
    subst r
    exact (ne_of_gt critThirtyThree_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyThree_neg_of_lt_root {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyThree r₀ = 0) : critThirtyThree r < 0 := by
  have hlt := strictMonoOn_critThirtyThree hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyThree_pos_of_root_lt {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyThree r₀ = 0) : 0 < critThirtyThree r := by
  have hlt := strictMonoOn_critThirtyThree hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyThree_Ici : ContinuousOn fThirtyThree (Set.Ici (13 / 12 : ℝ)) := by
  intro r hr
  change 13 / 12 ≤ r at hr
  exact (hasDerivAt_fThirtyThree (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyThree_pos_of_lt_root {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyThree r₀ = 0) : 0 < deriv fThirtyThree r := by
  rw [(hasDerivAt_fThirtyThree (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 31 * critThirtyThree r := by
    have hpos : 0 < (4 * r ^ 31) * (-critThirtyThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyThree_neg_of_root_lt {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyThree r₀ = 0) : deriv fThirtyThree r < 0 := by
  rw [(hasDerivAt_fThirtyThree (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 31 * critThirtyThree r < 0 := by
    have hpos : 0 < (4 * r ^ 31) * critThirtyThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyThree maximizerUpperThirtyThree,
      critThirtyThree r₀ = 0 ∧
      IsMaxOn fThirtyThree (Set.Ici (13 / 12 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (13 / 12 : ℝ), r ≠ r₀ → fThirtyThree r < fThirtyThree r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyThree_root
  have hr₀2 : 13 / 12 ≤ r₀ := by
    have hlow : 13 / 12 ≤ maximizerLowerThirtyThree := by
      norm_num [maximizerLowerThirtyThree]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyThree (Icc (13 / 12 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (13 / 12 : ℝ) r₀)
    · exact continuousOn_fThirtyThree_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyThree_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyThree (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyThree_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 13 / 12 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyThree_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (13 / 12 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyThreeNum (r : ℝ) : ℝ :=
  65 * r ^ 33 + 4290 * r - 4160

noncomputable def criticalValueThirtyThreeDen (r : ℝ) : ℝ :=
  65 * r ^ 33 + 66 * r + 64

noncomputable def criticalValueThirtyThree (r : ℝ) : ℝ :=
  criticalValueThirtyThreeNum r / criticalValueThirtyThreeDen r

lemma criticalValueThirtyThreeDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyThreeDen r := by
  unfold criticalValueThirtyThreeDen
  positivity

lemma fThirtyThree_eq_criticalValueThirtyThree_of_critThirtyThree_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyThree r = 0) : fThirtyThree r = criticalValueThirtyThree r := by
  have hD : 0 < fThirtyThreeDen r := fThirtyThreeDen_pos hr
  have hB : 0 < criticalValueThirtyThreeDen r := criticalValueThirtyThreeDen_pos hr.le
  change fThirtyThreeNum r / fThirtyThreeDen r = criticalValueThirtyThreeNum r / criticalValueThirtyThreeDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyThreeNum r * criticalValueThirtyThreeDen r -
      criticalValueThirtyThreeNum r * fThirtyThreeDen r = 4 * critThirtyThree r := by
    unfold fThirtyThreeNum fThirtyThreeDen criticalValueThirtyThreeNum criticalValueThirtyThreeDen critThirtyThree
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyThreeNum (r : ℝ) :
    HasDerivAt criticalValueThirtyThreeNum (2145 * r ^ 32 + 4290) r := by
  unfold criticalValueThirtyThreeNum
  convert (((hasDerivAt_pow 33 r).const_mul (65 : ℝ)).add
    ((hasDerivAt_id r).const_mul (4290 : ℝ))) |>.sub_const 4160 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyThreeDen (r : ℝ) :
    HasDerivAt criticalValueThirtyThreeDen (2145 * r ^ 32 + 66) r := by
  unfold criticalValueThirtyThreeDen
  convert (((hasDerivAt_pow 33 r).const_mul (65 : ℝ)).add
    ((hasDerivAt_id r).const_mul (66 : ℝ))) |>.add_const 64 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyThree {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyThree
      (274560 * (-32 * r ^ 33 + 33 * r ^ 32 + 2) / (criticalValueThirtyThreeDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyThreeNum (2145 * r ^ 32 + 4290) r :=
    hasDerivAt_criticalValueThirtyThreeNum r
  have hD : HasDerivAt criticalValueThirtyThreeDen (2145 * r ^ 32 + 66) r :=
    hasDerivAt_criticalValueThirtyThreeDen r
  have hne : criticalValueThirtyThreeDen r ≠ 0 := (criticalValueThirtyThreeDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyThree
  refine h.congr_deriv ?_
  have hB : 0 < 65 * r ^ 33 + 66 * r + 64 := by positivity
  unfold criticalValueThirtyThreeNum criticalValueThirtyThreeDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyThree :
    StrictAntiOn criticalValueThirtyThree (Set.Ici (13 / 12 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (13 / 12 : ℝ))
  · intro r hr
    change 13 / 12 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyThree (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 13 / 12 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyThree hr0).deriv]
    have hnum : 274560 * (-32 * r ^ 33 + 33 * r ^ 32 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyThree_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyThreeDen_pos hr0))


noncomputable def maximumLowerThirtyThree : ℝ := 1327249210840007397 / 1000000000000000000
noncomputable def maximumUpperThirtyThree : ℝ := 1327249210840007403 / 1000000000000000000
noncomputable def thirtyThreeWitnessValue : ℝ := maximumLowerThirtyThree
noncomputable def thirtyThreeCap : ℝ := maximumUpperThirtyThree
noncomputable def thirtyThreePos : ℝ := (thirtyThreeCap + 1) / 2

lemma maximumLowerThirtyThree_le_criticalValueThirtyThree_upper :
    maximumLowerThirtyThree ≤ criticalValueThirtyThree maximizerUpperThirtyThree := by
  norm_num [maximumLowerThirtyThree, criticalValueThirtyThree, criticalValueThirtyThreeNum,
    criticalValueThirtyThreeDen, maximizerUpperThirtyThree]

lemma criticalValueThirtyThree_lower_le_maximumUpperThirtyThree :
    criticalValueThirtyThree maximizerLowerThirtyThree ≤ maximumUpperThirtyThree := by
  norm_num [maximumUpperThirtyThree, criticalValueThirtyThree, criticalValueThirtyThreeNum,
    criticalValueThirtyThreeDen, maximizerLowerThirtyThree]

lemma fThirtyThree_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyThree maximizerUpperThirtyThree)
    (hroot : critThirtyThree r₀ = 0) :
    maximumLowerThirtyThree ≤ fThirtyThree r₀ ∧ fThirtyThree r₀ ≤ maximumUpperThirtyThree := by
  have hLdom : 13 / 12 ≤ maximizerLowerThirtyThree := by
    norm_num [maximizerLowerThirtyThree]
  have hUdom : 13 / 12 ≤ maximizerUpperThirtyThree := by
    norm_num [maximizerUpperThirtyThree]
  have hrdom : 13 / 12 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyThree_eq_criticalValueThirtyThree_of_critThirtyThree_eq_zero hrpos hroot
  have hlower : criticalValueThirtyThree maximizerUpperThirtyThree ≤ fThirtyThree r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyThree hrdom hUdom hr₀.2).le
  have hupper : fThirtyThree r₀ ≤ criticalValueThirtyThree maximizerLowerThirtyThree := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyThree hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyThree_le_criticalValueThirtyThree_upper.trans hlower,
    hupper.trans criticalValueThirtyThree_lower_le_maximumUpperThirtyThree⟩

theorem exists_twoLevelThirtyThree_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyThree maximizerUpperThirtyThree,
      critThirtyThree r₀ = 0 ∧
      IsMaxOn fThirtyThree (Set.Ici (13 / 12 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (13 / 12 : ℝ), r ≠ r₀ → fThirtyThree r < fThirtyThree r₀) ∧
      maximumLowerThirtyThree ≤ fThirtyThree r₀ ∧ fThirtyThree r₀ ≤ maximumUpperThirtyThree := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyThree_unique_maximizer
  have hbounds := fThirtyThree_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyThree_value_width :
    maximumUpperThirtyThree - maximumLowerThirtyThree = 6 / 1000000000000000000 := by
  norm_num [maximumUpperThirtyThree, maximumLowerThirtyThree]

lemma fThirtyThree_le_sharpMenuConstant {r : ℝ} (hr : 13 / 12 ≤ r) :
    fThirtyThree r ≤ sharpMenuConstant 3 33 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 33) (c := fThirtyThree r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyThree_twoLevel_of_thirteen_twelfths_le hr)

lemma maximumLowerThirtyThree_le_sharpMenuConstant :
    maximumLowerThirtyThree ≤ sharpMenuConstant 3 33 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyThree_root
  have hLdom : 13 / 12 ≤ maximizerLowerThirtyThree := by
    norm_num [maximizerLowerThirtyThree]
  have hrdom : 13 / 12 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyThree_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyThree_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163414001551821/1000000000000000`. On `[12/13, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyThreeSign (t : ℝ) : ℝ :=
  4096 * t ^ 66 - 4356 * t ^ 65 - 260 * t ^ 33 - 1089 * t + 1024

lemma hasDerivAt_capNormThirtyThreeSign (t : ℝ) :
    HasDerivAt capNormThirtyThreeSign
      (270336 * t ^ 65 - 283140 * t ^ 64 - 8580 * t ^ 32 - 1089) t := by
  unfold capNormThirtyThreeSign
  convert (((((hasDerivAt_pow 66 t).const_mul (4096 : ℝ)).sub
    ((hasDerivAt_pow 65 t).const_mul (4356 : ℝ))).sub
    ((hasDerivAt_pow 33 t).const_mul (260 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1089 : ℝ))) |>.add_const 1024 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyThreeSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    270336 * t ^ 65 - 283140 * t ^ 64 - 8580 * t ^ 32 - 1089 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 64)
  have hpow : t ^ 65 ≤ t ^ 64 := by
    rw [show 65 = 64 + 1 by norm_num, pow_succ]
    nlinarith
  have h32 := pow_nonneg ht0 32
  have h64 := pow_nonneg ht0 64
  nlinarith

lemma strictAntiOn_capNormThirtyThreeSign :
    StrictAntiOn capNormThirtyThreeSign (Icc (12 / 13 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (12 / 13 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyThreeSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyThreeSign t).deriv]
    exact capNormThirtyThreeSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyThreeSign_endpoint_neg :
    capNormThirtyThreeSign (12 / 13 : ℝ) < 0 := by
  norm_num [capNormThirtyThreeSign]

lemma hasDerivAt_capNormThirtyThree {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyThree
      (2 * t ^ 31 * capNormThirtyThreeSign t /
        ((1 + 2 * t ^ 33) ^ 2 * (1 + 2 * t ^ 32) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 33) (66 * t ^ 32) t := by
    convert ((hasDerivAt_pow 33 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 32) (64 * t ^ 31) t := by
    convert ((hasDerivAt_pow 32 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 33 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 32 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (33 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (32 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyThree
  refine h.congr_deriv ?_
  unfold capNormThirtyThreeSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyThree_Icc :
    StrictAntiOn capNormThirtyThree (Icc (12 / 13 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (12 / 13 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyThree (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyThree ht0).deriv]
    have hmem : t ∈ Icc (12 / 13 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (12 / 13 : ℝ) ∈ Icc (12 / 13 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyThreeSign t < 0 :=
      (strictAntiOn_capNormThirtyThreeSign hleft hmem ht.1).trans
        capNormThirtyThreeSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 33 := by positivity
    have hB : 0 < 1 + 2 * t ^ 32 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 31) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyThree_endpoint_le_complementCap :
    capNormThirtyThree (12 / 13 : ℝ) ≤ 1163414001551821 / 1000000000000000 := by
  norm_num [capNormThirtyThree]

lemma capNormThirtyThree_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyThree t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 33 := by positivity
  have hB : 0 < 1 + 2 * t ^ 32 := by positivity
  have hg : capNormThirtyThree t =
      (1 + 66 * t ^ 32 - 64 * t ^ 33) /
        ((1 + 2 * t ^ 33) * (1 + 2 * t ^ 32)) := by
    unfold capNormThirtyThree
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 33 * t - 32 + 2 * t ^ 33 := by
    nlinarith [pow_nonneg ht0 33]
  have hfactor : (1 + 2 * t ^ 33) * (1 + 2 * t ^ 32) -
      (1 + 66 * t ^ 32 - 64 * t ^ 33) =
      2 * t ^ 32 * (33 * t - 32 + 2 * t ^ 33) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 33) * (1 + 2 * t ^ 32) -
      (1 + 66 * t ^ 32 - 64 * t ^ 33) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyThree_le_complementCap {t : ℝ} (ht : 12 / 13 ≤ t) :
    capNormThirtyThree t ≤ 1163414001551821 / 1000000000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (12 / 13 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (12 / 13 : ℝ) ∈ Icc (12 / 13 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyThree_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyThree_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyThree_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163414001551821 / 1000000000000000)


lemma one_le_thirtyThreePos : 1 ≤ thirtyThreePos := by
  norm_num [thirtyThreePos, thirtyThreeCap, maximumUpperThirtyThree]

lemma complementCap_le_thirtyThreePos : 1163414001551821 / 1000000000000000 ≤ thirtyThreePos := by
  norm_num [thirtyThreePos, thirtyThreeCap, maximumUpperThirtyThree]

lemma one_add_negThirtyThree_le_thirtyThreePos : 1 + 18 / 125 ≤ thirtyThreePos := by
  norm_num [thirtyThreePos, thirtyThreeCap, maximumUpperThirtyThree]

lemma capNormThirtyThree_le_thirtyThreePos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyThree t ≤ thirtyThreePos := by
  by_cases hsmall : t ≤ 12 / 13
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyThree 0 = 1 := by norm_num [capNormThirtyThree]
      rw [h0]
      exact one_le_thirtyThreePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyThree_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (13 / 12 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyThree (1 / t) ≤ fThirtyThree r₀ := hmax hmem
      rw [fThirtyThree_inv_eq_capNormThirtyThree htpos] at hle
      have hup' : fThirtyThree r₀ ≤ thirtyThreeCap := by simpa [thirtyThreeCap] using hup
      dsimp [thirtyThreePos]
      linarith
  · have hlarge : 12 / 13 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyThree_le_complementCap hlarge).trans complementCap_le_thirtyThreePos


lemma power_mean_thirtyThree_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 32 + v ^ 32) ^ 33 ≤ 2 * (u ^ 33 + v ^ 33) ^ 32 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 32, v ^ 32]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (33 : ℝ) / 32) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 32) ^ ((33 : ℝ) / 32) = u ^ 33 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 32) ^ ((33 : ℝ) / 32) = v ^ 33 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 32 + 1 / 2 * v ^ 32
  let B : ℝ := 1 / 2 * u ^ 33 + 1 / 2 * v ^ 33
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((33 : ℝ) / 32) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 32
  have hleft : (A ^ ((33 : ℝ) / 32)) ^ (32 : ℕ) = A ^ (33 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 32 + 1 / 2 * v ^ 32 = (u ^ 32 + v ^ 32) / 2 by ring,
    show 1 / 2 * u ^ 33 + 1 / 2 * v ^ 33 = (u ^ 33 + v ^ 33) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyThree_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 33 q a =
      33 / (∑ b ∈ t, (q a / q b) ^ 33) -
        32 / (∑ b ∈ t, (q a / q b) ^ 32) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-32 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-33 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 32 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 33 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-32 : ℝ) = ((q b) ^ 32)⁻¹ := by
    rw [show (-32 : ℝ) = -((32 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-33 : ℝ) = ((q b) ^ 33)⁻¹ := by
    rw [show (-33 : ℝ) = -((33 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 32) =
      q a ^ 32 * ∑ b ∈ t, q b ^ (-32 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 32) = ∑ b ∈ t, q a ^ 32 * ((q b) ^ 32)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 32 * ∑ b ∈ t, ((q b) ^ 32)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 32 * ∑ b ∈ t, q b ^ (-32 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 33) =
      q a ^ 33 * ∑ b ∈ t, q b ^ (-33 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 33) = ∑ b ∈ t, q a ^ 33 * ((q b) ^ 33)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 33 * ∑ b ∈ t, ((q b) ^ 33)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 33 * ∑ b ∈ t, q b ^ (-33 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-three coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyThree_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 33 q a =
      33 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33) -
        32 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 32) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 32) =
          (q a / q a) ^ 32 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 32) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 33) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 33) =
          (q a / q a) ^ 33 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 33) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyThree_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-three coefficient on at most three actions is at most
`thirtyThreePos`. -/
lemma menuCoeff_thirtyThree_le_thirtyThreePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 33 q a ≤ thirtyThreePos := by
  classical
  rw [menuCoeff_thirtyThree_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyThree] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 32) (c := thirtyThreePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyThree_two hu hv)
      (fun u hu => by simpa [capNormThirtyThree] using capNormThirtyThree_le_thirtyThreePos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-32 : ℝ)) / (∑ a ∈ t, q a ^ (-33 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-33 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-33 : ℝ) ≤ q a ^ (-32 : ℝ) := by
    intro a ha
    rw [show (-32 : ℝ) = 1 + (-33) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyThree_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 33 q a =
      (q a ^ (-33 : ℝ) / (∑ b ∈ t, q b ^ (-33 : ℝ))) *
        (33 - 32 * q a / ((∑ b ∈ t, q b ^ (-32 : ℝ)) /
          (∑ b ∈ t, q b ^ (-33 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-32 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-33 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-32 : ℝ) = q a * q a ^ (-33 : ℝ) := by
    rw [show (-32 : ℝ) = 1 + (-33) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (33/32)^2`. -/
lemma bernoulliThirtyThree_left_identity (x : ℝ) :
    (32 / 33 : ℝ) ^ 65 * ((33 / 32 : ℝ) ^ 2) ^ 33 *
      (1 + 33 * (x / ((33 / 32 : ℝ) ^ 2) - 1)) = 32 * x - 33 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyThree_right_identity (x : ℝ) :
    (32 / 33 : ℝ) ^ 65 * ((33 / 32 : ℝ) ^ 2) ^ 33 *
      (x / ((33 / 32 : ℝ) ^ 2)) ^ 33 =
    (32 / 33 : ℝ) ^ 65 * x ^ 33 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyThree_mul_le {x : ℝ} (hx : 33 / 32 ≤ x) :
    x ^ (-33 : ℝ) * (32 * x - 33) ≤ (32 / 33 : ℝ) ^ 65 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-33 : ℝ) = (x ^ (33 : ℕ))⁻¹ := by
    rw [show (-33 : ℝ) = -((33 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (33 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((33 / 32 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((33 / 32 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 33
  have hM : 0 ≤ (32 / 33 : ℝ) ^ 65 * ((33 / 32 : ℝ) ^ 2) ^ 33 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyThree_left_identity, bernoulliThirtyThree_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyThree_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 33 q a ≤ (32 / 33) ^ 65 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-32 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-33 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-33 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 33 q a =
      (q a ^ (-33 : ℝ) / Z₁₁) * (33 - 32 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyThree_eq_ratio ht hq ha
  have hM : 0 ≤ (32 / 33 : ℝ) ^ 65 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 33 q a
  · linarith
  have hcneg : menuCoeff t 33 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-33 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 33 - 32 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-33 : ℝ) / Z₁₁) * (33 - 32 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (33 : ℝ) / 32 < q a / μ := by
    have h1 : 33 < (32 * q a) / μ := by linarith [hbracket]
    have h2 : 33 * μ < 32 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 33 / 32 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-33 : ℝ) = q a₀ ^ (-33 : ℝ) * x ^ (-33 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-33 : ℝ) / Z₁₁ ≤ x ^ (-33 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-33 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 32 * q a / q a₀ - 33 = 32 * x - 33 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-33 : ℝ) / Z₁₁) * (33 - 32 * q a / μ)) =
        (q a ^ (-33 : ℝ) / Z₁₁) * (32 * q a / μ - 33) := by ring
    _ ≤ (q a ^ (-33 : ℝ) / Z₁₁) * (32 * q a / q a₀ - 33) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 32 * q a / μ = 32 * (q a / μ) := by ring
      have h2q0 : 32 * q a / q a₀ = 32 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-33 : ℝ) / Z₁₁) * (32 * x - 33) := by rw [hfactor]
    _ ≤ x ^ (-33 : ℝ) * (32 * x - 33) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (32 / 33) ^ 65 := rpow_neg_thirtyThree_mul_le hx

lemma neg_thirtyThree_constant_le_18_125 : (32 / 33 : ℝ) ^ 65 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyThree_le_thirtyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 33 q a|) ≤ thirtyThreeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyThreePos - 1 = thirtyThreeCap := by
    dsimp [thirtyThreePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 33 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyThreePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyThree_le_thirtyThreePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyThree_le ht hq ha₀ hmin ha).trans
      neg_thirtyThree_constant_le_18_125)
    one_le_thirtyThreePos one_add_negThirtyThree_le_thirtyThreePos

lemma menuMeanBound_fin_three_thirtyThree_thirtyThreeCap :
    MenuMeanBound (Fin 3) 3 33 thirtyThreeCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyThree_le_thirtyThreeCap ht hcard hq

lemma universalMenuBound_three_thirtyThree_thirtyThreeCap :
    UniversalMenuBound 3 33 thirtyThreeCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyThree_le_thirtyThreeCap ht hcard hq

lemma sharpMenuConstant_three_thirtyThree_le_thirtyThreeCap :
    sharpMenuConstant 3 33 ≤ thirtyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyThree_thirtyThreeCap

noncomputable def thirtyThreeRationalWitnessValue : ℝ := fThirtyThree maximizerUpperThirtyThree

lemma sum_abs_menuCoeff_thirtyThree_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 33
      (witnessQ maximizerUpperThirtyThree) a|) = thirtyThreeRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyThree_twoLevel_of_thirteen_twelfths_le
    (by norm_num [maximizerUpperThirtyThree] : 13 / 12 ≤ maximizerUpperThirtyThree)]
  rfl

lemma thirtyThreeRationalWitnessValue_le_sharpMenuConstant :
    thirtyThreeRationalWitnessValue ≤ sharpMenuConstant 3 33 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 33) (c := thirtyThreeRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyThree)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyThree]) i)
    sum_abs_menuCoeff_thirtyThree_twoLevel_maximizerUpper

lemma thirtyThreeWitnessValue_le_thirtyThreeRationalWitnessValue :
    thirtyThreeWitnessValue ≤ thirtyThreeRationalWitnessValue := by
  norm_num [thirtyThreeWitnessValue, maximumLowerThirtyThree, thirtyThreeRationalWitnessValue,
    fThirtyThree, fThirtyThreeNum, fThirtyThreeDen, maximizerUpperThirtyThree]

lemma thirtyThreeWitnessValue_le_sharpMenuConstant :
    thirtyThreeWitnessValue ≤ sharpMenuConstant 3 33 :=
  thirtyThreeWitnessValue_le_thirtyThreeRationalWitnessValue.trans
    thirtyThreeRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyThree_bracket_thirtyThreeCap :
    thirtyThreeWitnessValue ≤ sharpMenuConstant 3 33 ∧
      sharpMenuConstant 3 33 ≤ thirtyThreeCap :=
  ⟨thirtyThreeWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyThree_le_thirtyThreeCap⟩

lemma thirtyThreeCap_bracket_width :
    thirtyThreeCap - thirtyThreeWitnessValue = 6 / 1000000000000000000 := by
  norm_num [thirtyThreeCap, thirtyThreeWitnessValue, maximumUpperThirtyThree, maximumLowerThirtyThree]

lemma thirtyThreeCap_eq_explicit : thirtyThreeCap = 1327249210840007403 / 1000000000000000000 := by
  rfl

lemma thirtyThreePos_eq_explicit : thirtyThreePos = 2327249210840007403 / 2000000000000000000 := by
  norm_num [thirtyThreePos, thirtyThreeCap, maximumUpperThirtyThree]

lemma thirtyThreeCap_lt_four_thirds : thirtyThreeCap < 4 / 3 := by
  norm_num [thirtyThreeCap, maximumUpperThirtyThree]

lemma sharpMenuConstant_three_thirtyThree_lt_four_thirds :
    sharpMenuConstant 3 33 < 4 / 3 :=
  sharpMenuConstant_three_thirtyThree_le_thirtyThreeCap.trans_lt thirtyThreeCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyThree_explicit :
    MenuMeanBound (Fin 3) 3 33 (1327249210840007403 / 1000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyThree_le_thirtyThreeCap (A := Fin 3) ht hcard hq
  norm_num [thirtyThreeCap, maximumUpperThirtyThree] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyThree_bracket_explicit :
    (1327249210840007397 / 1000000000000000000 : ℝ) ≤ sharpMenuConstant 3 33 ∧
      sharpMenuConstant 3 33 ≤ 1327249210840007403 / 1000000000000000000 := by
  simpa only [thirtyThreeWitnessValue, thirtyThreeCap, maximumLowerThirtyThree, maximumUpperThirtyThree] using
    sharpMenuConstant_three_thirtyThree_bracket_thirtyThreeCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyThreeTightM3

import Trial.Rules.RoughCapFiveFourSymmetricMax
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sharper rational bracket for the five-action exponent-four symmetric maximum

This file refines the value bracket of
`SafeAgents.Rough.Cap4.FiveFourSymmetricMax` from width below `10⁻⁸` to width
below `10⁻³⁰`, by localizing the unique critical root of `critFiveFour` near
`2.3687311986805158082` with exact rational endpoints of width `10⁻³⁰`.

The interval endpoints are chosen so that `critFiveFour` changes sign exactly
across the interval; the existing strict monotonicity and uniqueness lemmas
then turn the endpoint values into a strict bracket for the unique maximizer.
-/

namespace SafeAgents.Rough.Cap4.FiveFourSymmetricTight

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.FiveFourSymmetricMax

set_option maxHeartbeats 4000000

/-- A tighter rational lower endpoint for the unique critical root. -/
noncomputable def tightRootLower : ℝ :=
  1184365599340257904102089316591 / 500000000000000000000000000000

/-- A tighter rational upper endpoint for the unique critical root. -/
noncomputable def tightRootUpper : ℝ :=
  2368731198680515808204178633183 / 1000000000000000000000000000000

/-- Exact symmetric value at `tightRootUpper`. -/
noncomputable def tightWitnessValue : ℝ :=
  911776575740020273123334602426955500033880470948181126875557188829231492946402306809757735426098522657834722339177270691997089796681307380442218904904422372831586613997061229504908108251620928619606143152751216927 /
  613509069214562998327142918582116218745467761936560678907265090587976621126526453907159933357448205177377311953111976361093089796681307380442218904904422372831586613997061229504908108251620928619606143152751216927

/-- Exact reduced critical value at `tightRootLower`. -/
noncomputable def tightMaxUpperBound : ℝ :=
  8368172986586714357280781000614763983199393331975788506179892954362354661283957850954601593179429745474330833936150908909 /
  5630710589225682740872423734250763983199393331975788506179892954362354661283957850954601593179429745474330833936150908909

lemma tightRoot_interval_width :
    tightRootUpper - tightRootLower = 1 / 1000000000000000000000000000000 := by
  norm_num [tightRootUpper, tightRootLower]

lemma tightRootLower_gt_two : (2 : ℝ) < tightRootLower := by
  norm_num [tightRootLower]

lemma tightRootUpper_gt_two : (2 : ℝ) < tightRootUpper := by
  norm_num [tightRootUpper]

lemma critFiveFour_tightLower_neg : critFiveFour tightRootLower < 0 := by
  norm_num [critFiveFour, tightRootLower]

lemma critFiveFour_tightUpper_pos : 0 < critFiveFour tightRootUpper := by
  norm_num [critFiveFour, tightRootUpper]

/-- The critical polynomial has a root in the tight rational interval. -/
lemma exists_critFiveFour_root_tight :
    ∃ r ∈ Ioo tightRootLower tightRootUpper, critFiveFour r = 0 := by
  have hcont : ContinuousOn critFiveFour
      (Icc tightRootLower tightRootUpper) := by
    unfold critFiveFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiveFour tightRootLower)
      (critFiveFour tightRootUpper) :=
    ⟨critFiveFour_tightLower_neg.le, critFiveFour_tightUpper_pos.le⟩
  have hle : tightRootLower ≤ tightRootUpper := by
    have hw := tightRoot_interval_width
    linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc hle hcont hzero
  have hrlow : r ≠ tightRootLower := by
    intro h
    subst r
    exact (ne_of_lt critFiveFour_tightLower_neg) hreq
  have hrhigh : r ≠ tightRootUpper := by
    intro h
    subst r
    exact (ne_of_gt critFiveFour_tightUpper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on the tight interval (and hence on
`r ≥ 2`). -/
theorem exists_unique_critFiveFour_root_tight :
    ∃! r : ℝ, r ∈ Ioo tightRootLower tightRootUpper ∧ critFiveFour r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critFiveFour_root_tight
  refine ⟨r, ⟨hr, hroot⟩, ?_⟩
  intro y hy
  have hy2 : 2 ≤ y := (lt_trans tightRootLower_gt_two hy.1.1).le
  have hr2 : 2 ≤ r := (lt_trans tightRootLower_gt_two hr.1).le
  exact critFiveFour_root_unique_on_Ici hy2 hr2 hy.2 hroot

lemma symValueFiveFour_tightRootUpper :
    symValueFiveFour tightRootUpper = tightWitnessValue := by
  norm_num [symValueFiveFour, symDenFiveFour, tightRootUpper, tightWitnessValue]

lemma reducedValueFiveFour_tightRootLower :
    reducedValueFiveFour tightRootLower = tightMaxUpperBound := by
  norm_num [reducedValueFiveFour, tightRootLower, tightMaxUpperBound]

lemma tight_bracket_width_lt_1e_30 :
    0 < tightMaxUpperBound - tightWitnessValue ∧
      tightMaxUpperBound - tightWitnessValue < 1 / 1000000000000000000000000000000 := by
  constructor <;> norm_num [tightWitnessValue, tightMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer,
with a bracket of width below `10⁻³⁰`. -/
theorem exists_symValueFiveFour_maximizer_value_tight_bounds :
    ∃ r₀ ∈ Ioo tightRootLower tightRootUpper,
      critFiveFour r₀ = 0 ∧
      IsMaxOn symValueFiveFour (Set.Ici 2) r₀ ∧
      tightWitnessValue < symValueFiveFour r₀ ∧
      symValueFiveFour r₀ < tightMaxUpperBound ∧
      tightMaxUpperBound - tightWitnessValue < 1 / 1000000000000000000000000000000 := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_symValueFiveFour_unique_maximizer
  have hr₀2 : 2 < r₀ := (by norm_num [maximizerLower] : (2 : ℝ) < maximizerLower).trans hr₀.1
  have hr₀_gt_lo : tightRootLower < r₀ := by
    by_contra! h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hpos := critFiveFour_pos_of_root_lt
        (r := tightRootLower) (r₀ := r₀) tightRootLower_gt_two hr₀2 hlt hroot
      exact lt_asymm hpos critFiveFour_tightLower_neg
    · have heq' : critFiveFour tightRootLower = 0 := by
        rw [← heq, hroot]
      exact (ne_of_lt critFiveFour_tightLower_neg) heq'
  have hr₀_lt_hi : r₀ < tightRootUpper := by
    by_contra! h
    rcases lt_or_eq_of_le h with hlt | heq
    · have hneg := critFiveFour_neg_of_lt_root
        (r := tightRootUpper) (r₀ := r₀) tightRootUpper_gt_two hr₀2 hlt hroot
      exact lt_asymm critFiveFour_tightUpper_pos hneg
    · have heq' : critFiveFour tightRootUpper = 0 := by
        rw [heq, hroot]
      exact (ne_of_gt critFiveFour_tightUpper_pos) heq'
  have htight : tightRootLower < r₀ ∧ r₀ < tightRootUpper := ⟨hr₀_gt_lo, hr₀_lt_hi⟩
  refine ⟨r₀, htight, hroot, hmax, ?_, ?_, tight_bracket_width_lt_1e_30.2⟩
  · have h := hunique tightRootUpper
      (by change 2 ≤ tightRootUpper; exact tightRootUpper_gt_two.le)
      (ne_of_gt hr₀_lt_hi)
    rwa [symValueFiveFour_tightRootUpper] at h
  · calc
      symValueFiveFour r₀ = reducedValueFiveFour r₀ :=
        symValueFiveFour_eq_reduced_of_crit_eq_zero (by linarith) hroot
      _ < reducedValueFiveFour tightRootLower :=
        strictAntiOn_reducedValueFiveFour
          (Set.mem_Ici.mpr tightRootLower_gt_two.le)
          (Set.mem_Ici.mpr hr₀2.le)
          hr₀_gt_lo
      _ = tightMaxUpperBound := reducedValueFiveFour_tightRootLower

/-- Exact rational absolute-coefficient-sum certificate at `tightRootUpper`. -/
lemma coeffSum_fiveQOfFour_tightRootUpper :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 4
      (fiveQOfFour tightRootUpper) a|) = tightWitnessValue := by
  rw [coeffSum_fiveQOfFour_of_two_le
    (by norm_num [tightRootUpper] : (2 : ℝ) ≤ tightRootUpper),
    symValueFiveFour_tightRootUpper]

/-- The sharper exact rational lower bound, valid at every budget at least five. -/
theorem tightWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    tightWitnessValue ≤ sharpMenuConstant K 4 := by
  have h := fiveQOfFour_le_sharpMenuConstant hK (r := tightRootUpper)
    (by norm_num [tightRootUpper] : (2 : ℝ) ≤ tightRootUpper)
  rwa [symValueFiveFour_tightRootUpper] at h

/-- The new witness value strictly improves the previous exact value, and the
new upper bound is strictly below the previous one. -/
lemma tightWitness_improves_old :
    fiveSymFourWitnessValue < tightWitnessValue := by
  norm_num [fiveSymFourWitnessValue, tightWitnessValue]

lemma tightUpper_improves_old :
    tightMaxUpperBound < fiveSymFourMaxUpperBound := by
  norm_num [tightMaxUpperBound, fiveSymFourMaxUpperBound]

end SafeAgents.Rough.Cap4.FiveFourSymmetricTight

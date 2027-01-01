import Trial.Rules.EndlessChainLevelReadingKernel
import Mathlib

/-!
# Comparative statics of the constant-half two-room chain

For constant-half reading and unit durations, each scalar room map is constant
in its own value argument.  The nested fixed points can therefore be computed
explicitly for every edge value `v`.  We also identify these formulas with the
values of an arbitrary coupled solution, so the comparative statics apply to
all solutions, not only to the canonical ones constructed here.
-/

namespace SafeAgents.OpenHier.ChainComparativeStatics

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.WholeLow

/-- The lower-room value for constant-half reading, unit durations and edge value `v`. -/
noncomputable def halfChainLowerValueAt (v : ℝ) : ℝ :=
  1 + halfChainDiscount * (v - 1) / (2 - halfChainDiscount)

/-- The upper-room value for constant-half reading, unit durations and edge value `v`. -/
noncomputable def halfChainUpperValueAt (v : ℝ) : ℝ :=
  1 + (halfChainDiscount / (2 - halfChainDiscount)) ^ 2 * (v - 1)

/-- The unit-duration discount is strictly less than one. -/
theorem halfChainDiscount_lt_one : halfChainDiscount < 1 := by
  unfold halfChainDiscount expFactor
  rw [Real.exp_lt_one_iff]
  norm_num

/-- The affine slope of the lower value is positive. -/
theorem halfChainLowerSlope_pos :
    0 < halfChainDiscount / (2 - halfChainDiscount) :=
  div_pos halfChainDiscount_pos two_sub_halfChainDiscount_pos

/-- The affine slope of the lower value is less than one. -/
theorem halfChainLowerSlope_lt_one :
    halfChainDiscount / (2 - halfChainDiscount) < 1 := by
  rw [div_lt_one two_sub_halfChainDiscount_pos]
  linarith [halfChainDiscount_lt_one]

/-- The lower value minus one is its affine term. -/
theorem halfChainLowerValueAt_sub_one (v : ℝ) :
    halfChainLowerValueAt v - 1 =
      halfChainDiscount * (v - 1) / (2 - halfChainDiscount) := by
  unfold halfChainLowerValueAt
  ring

/-- The explicit lower value is the lower scalar fixed point for every `v`. -/
theorem halfChainLowerValueAt_fixed (v : ℝ) :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v
      (halfChainLowerValueAt v) = halfChainLowerValueAt v := by
  rw [selfRoomMap_constantHalf_unit]
  rfl

/-- The explicit upper value is the upper scalar fixed point, with the explicit
lower value as its outside value. -/
theorem halfChainUpperValueAt_fixed (v : ℝ) :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
      (halfChainLowerValueAt v) (halfChainUpperValueAt v) = halfChainUpperValueAt v := by
  rw [selfRoomMap_constantHalf_unit, halfChainLowerValueAt_sub_one]
  unfold halfChainUpperValueAt
  field_simp [two_sub_halfChainDiscount_pos.ne']

/-- The general formula specializes to the existing lower value at `v = 2`. -/
theorem halfChainLowerValueAt_two :
    halfChainLowerValueAt 2 = halfChainLowerValue := by
  unfold halfChainLowerValueAt halfChainLowerValue
  field_simp [two_sub_halfChainDiscount_pos.ne'] ; ring

/-- The general formula specializes to the existing upper value at `v = 2`. -/
theorem halfChainUpperValueAt_two :
    halfChainUpperValueAt 2 = halfChainUpperValue := by
  norm_num [halfChainUpperValueAt, halfChainUpperValue]

/-- The explicit lower value is positive for every positive edge value. -/
theorem halfChainLowerValueAt_pos {v : ℝ} (hv : 0 < v) :
    0 < halfChainLowerValueAt v := by
  have hmem := roomValueMap_mem_Icc (e₀ := halfChainDiscount) (v := v)
    (e := halfChainDiscount) hv halfChainDiscount_pos halfChainDiscount_le_one
    halfChainDiscount_pos halfChainDiscount_le_one
  have hmem' : halfChainLowerValueAt v ∈ Icc (min 1 v) (max 1 v) := by
    simpa only [roomValueMap, halfChainLowerValueAt] using hmem
  exact (lt_min zero_lt_one hv).trans_le hmem'.1

/-- The explicit upper value is positive for every positive edge value. -/
theorem halfChainUpperValueAt_pos {v : ℝ} (hv : 0 < v) :
    0 < halfChainUpperValueAt v := by
  have hlower := halfChainLowerValueAt_pos hv
  have hmem := roomValueMap_mem_Icc (e₀ := halfChainDiscount)
    (v := halfChainLowerValueAt v) (e := halfChainDiscount) hlower
    halfChainDiscount_pos halfChainDiscount_le_one
    halfChainDiscount_pos halfChainDiscount_le_one
  have heq : roomValueMap halfChainDiscount (halfChainLowerValueAt v) halfChainDiscount =
      halfChainUpperValueAt v := by
    rw [roomValueMap, halfChainLowerValueAt_sub_one]
    unfold halfChainUpperValueAt
    field_simp [two_sub_halfChainDiscount_pos.ne']
  rw [heq] at hmem
  exact (lt_min zero_lt_one hlower).trans_le hmem.1

/-- The canonical explicit values form a coupled two-room solution. -/
theorem moveCoupledChain_constantHalf_unit_canonical {v : ℝ} (hv : 0 < v) :
    MoveCoupledChain constantHalf 1 1 1 1 1 1 v chainUniformPolicy chainUnitCounts
      (canonicalChainLevel v (halfChainLowerValueAt v) (halfChainUpperValueAt v)) := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  apply moveCoupledChain_of_fixedPoints hφ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hv (halfChainLowerValueAt_pos hv) (halfChainUpperValueAt_pos hv)
  · simpa only [halfChainDiscount] using halfChainLowerValueAt_fixed v
  · simpa only [halfChainDiscount] using halfChainUpperValueAt_fixed v

/-- Every coupled solution with constant-half reading and unit durations has the
explicit lower and upper values. -/
theorem moveCoupledChain_constantHalf_unit_values {v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (_hv : 0 < v) (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L) :
    lowValues 1 L downHome = halfChainLowerValueAt v ∧
      lowValues 1 L upHome = halfChainUpperValueAt v := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  have hfixedL' : selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v
      (lowValues 1 L downHome) = lowValues 1 L downHome := by
    simpa only [halfChainDiscount] using hfixedL
  have hlower : lowValues 1 L downHome = halfChainLowerValueAt v :=
    selfRoomMap_constantHalf_unit_unique hfixedL' (halfChainLowerValueAt_fixed v)
  have hfixedU' : selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
      (halfChainLowerValueAt v) (lowValues 1 L upHome) = lowValues 1 L upHome := by
    rw [← hlower]
    simpa only [halfChainDiscount] using hfixedU
  exact ⟨hlower, selfRoomMap_constantHalf_unit_unique hfixedU' (halfChainUpperValueAt_fixed v)⟩

/-- The explicit lower value is strictly increasing in the edge value. -/
theorem halfChainLowerValueAt_strictMono : StrictMono halfChainLowerValueAt := by
  intro v w hvw
  unfold halfChainLowerValueAt
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right hvw 1) halfChainLowerSlope_pos
  have heq : halfChainDiscount * (w - 1) / (2 - halfChainDiscount) -
      halfChainDiscount * (v - 1) / (2 - halfChainDiscount) =
      (halfChainDiscount / (2 - halfChainDiscount)) * ((w - 1) - (v - 1)) := by
    ring
  linarith

/-- The explicit upper value is strictly increasing in the edge value. -/
theorem halfChainUpperValueAt_strictMono : StrictMono halfChainUpperValueAt := by
  intro v w hvw
  unfold halfChainUpperValueAt
  have hslope : 0 < (halfChainDiscount / (2 - halfChainDiscount)) ^ 2 :=
    sq_pos_of_pos halfChainLowerSlope_pos
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right hvw 1) hslope
  linarith

/-- Both explicit room values are strictly increasing together. -/
theorem halfChainValuesAt_strictMono {v w : ℝ} (hvw : v < w) :
    halfChainLowerValueAt v < halfChainLowerValueAt w ∧
      halfChainUpperValueAt v < halfChainUpperValueAt w :=
  ⟨halfChainLowerValueAt_strictMono hvw, halfChainUpperValueAt_strictMono hvw⟩

/-- Values at two arbitrary coupled solutions are strictly ordered when their
edge values are strictly ordered. -/
theorem moveCoupledChain_constantHalf_unit_values_strictMono {v w : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ} (hv : 0 < v) (hw : 0 < w) (hvw : v < w)
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L)
    (hc' : MoveCoupledChain constantHalf 1 1 1 1 1 1 w p' V' L') :
    lowValues 1 L downHome < lowValues 1 L' downHome ∧
      lowValues 1 L upHome < lowValues 1 L' upHome := by
  rw [(moveCoupledChain_constantHalf_unit_values hv hc).1,
    (moveCoupledChain_constantHalf_unit_values hw hc').1,
    (moveCoupledChain_constantHalf_unit_values hv hc).2,
    (moveCoupledChain_constantHalf_unit_values hw hc').2]
  exact halfChainValuesAt_strictMono hvw

/-- The explicit lower value is continuous in the edge value. -/
theorem continuous_halfChainLowerValueAt : Continuous halfChainLowerValueAt := by
  unfold halfChainLowerValueAt
  fun_prop (disch := exact two_sub_halfChainDiscount_pos.ne')

/-- The explicit upper value is continuous in the edge value. -/
theorem continuous_halfChainUpperValueAt : Continuous halfChainUpperValueAt := by
  unfold halfChainUpperValueAt
  fun_prop (disch := exact two_sub_halfChainDiscount_pos.ne')

/-- The lower value has a finite limit at the zero edge value. -/
theorem tendsto_halfChainLowerValueAt_zero :
    Tendsto halfChainLowerValueAt (𝓝 0)
      (𝓝 (1 - halfChainDiscount / (2 - halfChainDiscount))) := by
  have heq : halfChainLowerValueAt 0 =
      1 - halfChainDiscount / (2 - halfChainDiscount) := by
    unfold halfChainLowerValueAt
    ring
  rw [← heq]
  exact continuous_halfChainLowerValueAt.tendsto 0

/-- The upper value has a finite limit at the zero edge value. -/
theorem tendsto_halfChainUpperValueAt_zero :
    Tendsto halfChainUpperValueAt (𝓝 0)
      (𝓝 (1 - (halfChainDiscount / (2 - halfChainDiscount)) ^ 2)) := by
  have heq : halfChainUpperValueAt 0 =
      1 - (halfChainDiscount / (2 - halfChainDiscount)) ^ 2 := by
    unfold halfChainUpperValueAt
    ring
  rw [← heq]
  exact continuous_halfChainUpperValueAt.tendsto 0

/-- The lower boundary limit at zero is strictly positive. -/
theorem halfChainLowerValueAt_zero_limit_pos :
    0 < 1 - halfChainDiscount / (2 - halfChainDiscount) := by
  linarith [halfChainLowerSlope_lt_one]

/-- The upper boundary limit at zero is strictly positive. -/
theorem halfChainUpperValueAt_zero_limit_pos :
    0 < 1 - (halfChainDiscount / (2 - halfChainDiscount)) ^ 2 := by
  have h := mul_pos halfChainLowerSlope_pos
    (sub_pos.mpr halfChainLowerSlope_lt_one)
  nlinarith

/-- The lower value tends to infinity with the edge value. -/
theorem tendsto_halfChainLowerValueAt_atTop :
    Tendsto halfChainLowerValueAt atTop atTop := by
  let a := halfChainDiscount / (2 - halfChainDiscount)
  have ha : 0 < a := halfChainLowerSlope_pos
  have h : Tendsto (fun x : ℝ => a * x + (1 - a)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have heq : halfChainLowerValueAt = fun x : ℝ => a * x + (1 - a) := by
    funext x
    unfold halfChainLowerValueAt
    dsimp [a]
    ring
  rw [heq]
  exact h

/-- The upper value tends to infinity with the edge value. -/
theorem tendsto_halfChainUpperValueAt_atTop :
    Tendsto halfChainUpperValueAt atTop atTop := by
  let a := halfChainDiscount / (2 - halfChainDiscount)
  have ha : 0 < a ^ 2 := sq_pos_of_pos halfChainLowerSlope_pos
  have h : Tendsto (fun x : ℝ => a ^ 2 * x + (1 - a ^ 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have heq : halfChainUpperValueAt = fun x : ℝ => a ^ 2 * x + (1 - a ^ 2) := by
    funext x
    unfold halfChainUpperValueAt
    dsimp [a]
    ring
  rw [heq]
  exact h

/-- Non-strict comparative statics for arbitrary coupled solutions. -/
theorem moveCoupledChain_constantHalf_unit_values_mono {v w : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ} (hv : 0 < v) (hw : 0 < w) (hvw : v ≤ w)
    (hc : MoveCoupledChain constantHalf 1 1 1 1 1 1 v p V L)
    (hc' : MoveCoupledChain constantHalf 1 1 1 1 1 1 w p' V' L') :
    lowValues 1 L downHome ≤ lowValues 1 L' downHome ∧
      lowValues 1 L upHome ≤ lowValues 1 L' upHome := by
  rw [(moveCoupledChain_constantHalf_unit_values hv hc).1,
    (moveCoupledChain_constantHalf_unit_values hw hc').1,
    (moveCoupledChain_constantHalf_unit_values hv hc).2,
    (moveCoupledChain_constantHalf_unit_values hw hc').2]
  exact ⟨halfChainLowerValueAt_strictMono.monotone hvw,
    halfChainUpperValueAt_strictMono.monotone hvw⟩

/-- Any family of coupled solutions has continuous lower and upper room values
on the positive edge-value half-line. -/
theorem continuousOn_moveCoupledChain_constantHalf_unit_values
    (p : ℝ → Sit Unit Room → Bool → ℝ) (V : ℝ → Unit → Sit Unit Room → ℝ)
    (L : ℝ → Sit Unit Room → ℝ)
    (hc : ∀ v ∈ Ioi (0 : ℝ),
      MoveCoupledChain constantHalf 1 1 1 1 1 1 v (p v) (V v) (L v)) :
    ContinuousOn (fun v => lowValues 1 (L v) downHome) (Ioi 0) ∧
      ContinuousOn (fun v => lowValues 1 (L v) upHome) (Ioi 0) := by
  constructor
  · apply continuous_halfChainLowerValueAt.continuousOn.congr
    intro v hv
    exact (moveCoupledChain_constantHalf_unit_values hv (hc v hv)).1
  · apply continuous_halfChainUpperValueAt.continuousOn.congr
    intro v hv
    exact (moveCoupledChain_constantHalf_unit_values hv (hc v hv)).2

end SafeAgents.OpenHier.ChainComparativeStatics

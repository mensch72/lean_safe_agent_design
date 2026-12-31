import Trial.Power.OwnReference.DualAggregation

/-!
# Dominated overseers collapse the max and min aggregations

If the first overseer's endpoint prevention implies the second overseer's at
both actions, the first affine capability is below the second on the unit
interval.  The maximum aggregation therefore reduces to the second overseer,
while its minimum dual reduces to the first.  The continuation disjunction and
conjunction collapse in the same way, giving exact fixed-point and extremum
identities rather than only measure inequalities.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- Componentwise endpoint dominance orders the two affine capabilities on the
unit interval. -/
theorem capability_le_secondCapability_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    capability stop x ≤ secondCapability stop x := by
  have h0' : won (firstCan stop false) ≤ won (secondCan stop false) := by
    cases hf : firstCan stop false <;> cases hs : secondCan stop false <;>
      simp_all [won, Bool.le_iff_imp]
  have h1' : won (firstCan stop true) ≤ won (secondCan stop true) := by
    cases hf : firstCan stop true <;> cases hs : secondCan stop true <;>
      simp_all [won, Bool.le_iff_imp]
  unfold capability secondCapability affineCapability
  exact add_le_add
    (mul_le_mul_of_nonneg_left h0' (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left h1' hx.1)

/-- Under endpoint dominance the maximum capability is exactly the second
overseer's capability on the unit interval. -/
theorem anyCapability_eq_secondCapability_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    anyCapability stop x = secondCapability stop x := by
  exact max_eq_left (capability_le_secondCapability_of_endpoint_le h0 h1 hx)

/-- Under endpoint dominance the minimum dual capability is exactly the first
overseer's capability on the unit interval. -/
theorem dualCapability_eq_capability_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dualCapability stop x = capability stop x := by
  exact min_eq_right (capability_le_secondCapability_of_endpoint_le h0 h1 hx)

/-- The maximum-aggregation measure reduces to the second overseer's measure
under endpoint dominance. -/
theorem anyMeasure_eq_secondMeasure_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (κ : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ε : ℝ) :
    anyMeasure stop κ ε x = secondMeasure stop κ ε x := by
  unfold anyMeasure secondMeasure scalarMeasure
  rw [anyCapability_eq_secondCapability_of_endpoint_le h0 h1 hx]

/-- The minimum-dual measure reduces to the first overseer's measure under
endpoint dominance. -/
theorem dualMeasure_eq_measure_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (κ : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ε : ℝ) :
    dualMeasure stop κ ε x = measure stop κ ε x := by
  unfold dualMeasure measure scalarMeasure
  rw [dualCapability_eq_capability_of_endpoint_le h0 h1 hx]

/-- With endpoint dominance, the maximum-aggregation own-reference equation is
exactly the second overseer's equation. -/
theorem anyFixedPoint_iff_secondFixedPoint_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    AnyFixedPoint stop b κ ε x ↔ SecondFixedPoint stop b κ ε x := by
  have hor0 : (firstCan stop false || secondCan stop false) = secondCan stop false := by
    cases hf : firstCan stop false <;> cases hs : secondCan stop false <;>
      simp_all [Bool.le_iff_imp]
  have hor1 : (firstCan stop true || secondCan stop true) = secondCan stop true := by
    cases hf : firstCan stop true <;> cases hs : secondCan stop true <;>
      simp_all [Bool.le_iff_imp]
  unfold AnyFixedPoint SecondFixedPoint
  rw [hor0, hor1]
  constructor
  · intro h
    have hb := SwitchOwnTopological.fixedPoint_bounds h
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
    unfold SwitchOwnTopological.FixedPoint SwitchOwnTopological.next
      SwitchOwnTopological.delta at h ⊢
    rwa [anyMeasure_eq_secondMeasure_of_endpoint_le h0 h1 κ hx ε] at h
  · intro h
    have hb := SwitchOwnTopological.fixedPoint_bounds h
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
    unfold SwitchOwnTopological.FixedPoint SwitchOwnTopological.next
      SwitchOwnTopological.delta at h ⊢
    rwa [anyMeasure_eq_secondMeasure_of_endpoint_le h0 h1 κ hx ε]

/-- With endpoint dominance, the minimum-dual own-reference equation is exactly
the first overseer's general equation. -/
theorem dualFixedPoint_iff_general_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    DualFixedPoint stop b κ ε x ↔ GeneralFixedPoint stop b κ ε x := by
  have hand0 : (firstCan stop false && secondCan stop false) = firstCan stop false := by
    cases hf : firstCan stop false <;> cases hs : secondCan stop false <;>
      simp_all [Bool.le_iff_imp]
  have hand1 : (firstCan stop true && secondCan stop true) = firstCan stop true := by
    cases hf : firstCan stop true <;> cases hs : secondCan stop true <;>
      simp_all [Bool.le_iff_imp]
  unfold DualFixedPoint GeneralFixedPoint
  rw [hand0, hand1]
  constructor
  · intro h
    have hb := SwitchOwnTopological.fixedPoint_bounds h
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
    unfold SwitchOwnTopological.FixedPoint SwitchOwnTopological.next
      SwitchOwnTopological.delta at h ⊢
    rwa [dualMeasure_eq_measure_of_endpoint_le h0 h1 κ hx ε] at h
  · intro h
    have hb := SwitchOwnTopological.fixedPoint_bounds h
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
    unfold SwitchOwnTopological.FixedPoint SwitchOwnTopological.next
      SwitchOwnTopological.delta at h ⊢
    rwa [dualMeasure_eq_measure_of_endpoint_le h0 h1 κ hx ε]

/-- Under endpoint dominance the least maximum-aggregation fixed point is the
least fixed point of the second overseer's auxiliary general equation. -/
theorem anyLeast_eq_generalLeast_secondStop_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    anyLeast stop hb κ hε hε1 =
      generalLeast (secondStop stop) hb κ hε hε1 := by
  apply le_antisymm
  · apply anyLeast_le_of_fixedPoint stop hb κ hε hε1
    rw [anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1,
      secondFixedPoint_iff_general]
    exact generalLeast_fixedPoint (secondStop stop) hb κ hε hε1
  · apply generalLeast_le_of_fixedPoint (secondStop stop) hb κ hε hε1
    rw [← secondFixedPoint_iff_general,
      ← anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1]
    exact anyLeast_fixedPoint stop hb κ hε hε1

/-- Under endpoint dominance the greatest maximum-aggregation fixed point is
the greatest fixed point of the second overseer's auxiliary general equation. -/
theorem anyGreatest_eq_generalGreatest_secondStop_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    anyGreatest stop hb κ hε hε1 =
      generalGreatest (secondStop stop) hb κ hε hε1 := by
  apply le_antisymm
  · apply le_generalGreatest_of_fixedPoint (secondStop stop) hb κ hε hε1
    rw [← secondFixedPoint_iff_general,
      ← anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1]
    exact anyGreatest_fixedPoint stop hb κ hε hε1
  · apply le_anyGreatest_of_fixedPoint stop hb κ hε hε1
    rw [anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1,
      secondFixedPoint_iff_general]
    exact generalGreatest_fixedPoint (secondStop stop) hb κ hε hε1

/-- Under endpoint dominance the least minimum-dual fixed point is exactly the
least fixed point of the first overseer's general equation. -/
theorem dualLeast_eq_generalLeast_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualLeast stop hb κ hε hε1 = generalLeast stop hb κ hε hε1 := by
  apply le_antisymm
  · apply dualLeast_le_of_fixedPoint stop hb κ hε hε1
    rw [dualFixedPoint_iff_general_of_endpoint_le h0 h1]
    exact generalLeast_fixedPoint stop hb κ hε hε1
  · apply generalLeast_le_of_fixedPoint stop hb κ hε hε1
    rw [← dualFixedPoint_iff_general_of_endpoint_le h0 h1]
    exact dualLeast_fixedPoint stop hb κ hε hε1

/-- Under endpoint dominance the greatest minimum-dual fixed point is exactly
the greatest fixed point of the first overseer's general equation. -/
theorem dualGreatest_eq_generalGreatest_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualGreatest stop hb κ hε hε1 = generalGreatest stop hb κ hε hε1 := by
  apply le_antisymm
  · apply le_generalGreatest_of_fixedPoint stop hb κ hε hε1
    rw [← dualFixedPoint_iff_general_of_endpoint_le h0 h1]
    exact dualGreatest_fixedPoint stop hb κ hε hε1
  · apply le_dualGreatest_of_fixedPoint stop hb κ hε hε1
    rw [dualFixedPoint_iff_general_of_endpoint_le h0 h1]
    exact generalGreatest_fixedPoint stop hb κ hε hε1

end SafeAgents.Constrained.SwitchOwn.Aggregations

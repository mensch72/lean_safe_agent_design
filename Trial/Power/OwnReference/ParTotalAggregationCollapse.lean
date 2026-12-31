import Trial.Power.OwnReference.AggregationDominance
import Trial.Power.OwnReference.DualAggregationContinuity

/-!
# Endpoint-dominance collapse of the totalised aggregation extrema

The merged collapse identities concern the extrema at nonnegative strength.
Here they are extended to the totalised selections on every real strength:
below zero both sides reduce to the same default value `1 / 2`, and at
nonnegative strength the existing fixed-point collapse applies.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological

/-- Under endpoint dominance, the totalised least maximum-aggregation fixed
point is the totalised least fixed point of the second overseer, for every real
strength. -/
theorem anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    anyLeastTotal stop b κ hε hε1 =
      generalLeastTotal (secondStop stop) b κ hε hε1 := by
  by_cases hb : 0 ≤ b
  · rw [anyLeastTotal_of_nonneg stop hb κ hε hε1,
      generalLeastTotal_of_nonneg (secondStop stop) hb κ hε hε1]
    exact anyLeast_eq_generalLeast_secondStop_of_endpoint_le
      stop hb κ hε hε1 h0 h1
  · simp [anyLeastTotal, generalLeastTotal, hb]

/-- Under endpoint dominance, the totalised greatest maximum-aggregation fixed
point is the totalised greatest fixed point of the second overseer, for every
real strength. -/
theorem anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    anyGreatestTotal stop b κ hε hε1 =
      generalGreatestTotal (secondStop stop) b κ hε hε1 := by
  by_cases hb : 0 ≤ b
  · rw [anyGreatestTotal_of_nonneg stop hb κ hε hε1,
      generalGreatestTotal_of_nonneg (secondStop stop) hb κ hε hε1]
    exact anyGreatest_eq_generalGreatest_secondStop_of_endpoint_le
      stop hb κ hε hε1 h0 h1
  · simp [anyGreatestTotal, generalGreatestTotal, hb]

/-- Under endpoint dominance, the totalised least minimum-dual fixed point is
the totalised least general fixed point, for every real strength. -/
theorem dualLeastTotal_eq_generalLeastTotal_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualLeastTotal stop b κ hε hε1 =
      generalLeastTotal stop b κ hε hε1 := by
  by_cases hb : 0 ≤ b
  · rw [dualLeastTotal_of_nonneg stop hb κ hε hε1,
      generalLeastTotal_of_nonneg stop hb κ hε hε1]
    exact dualLeast_eq_generalLeast_of_endpoint_le stop hb κ hε hε1 h0 h1
  · simp [dualLeastTotal, generalLeastTotal, hb]

/-- Under endpoint dominance, the totalised greatest minimum-dual fixed point
is the totalised greatest general fixed point, for every real strength. -/
theorem dualGreatestTotal_eq_generalGreatestTotal_of_endpoint_le
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualGreatestTotal stop b κ hε hε1 =
      generalGreatestTotal stop b κ hε hε1 := by
  by_cases hb : 0 ≤ b
  · rw [dualGreatestTotal_of_nonneg stop hb κ hε hε1,
      generalGreatestTotal_of_nonneg stop hb κ hε hε1]
    exact dualGreatest_eq_generalGreatest_of_endpoint_le stop hb κ hε hε1 h0 h1
  · simp [dualGreatestTotal, generalGreatestTotal, hb]

end SafeAgents.Constrained.SwitchOwn.Aggregations

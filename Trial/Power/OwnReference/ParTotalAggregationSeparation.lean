import Trial.Power.OwnReference.ParAggregationBranchConsequences
import Trial.Power.OwnReference.ParTotalAggregationCollapse

/-!
# Totalised extremum separation at the middle `Par` reference

The merged separation theorems concern the selections defined at nonnegative
strength.  This file transports them to the totalised selections and also uses
the totalised endpoint-dominance collapse to separate the second-overseer
selections from the general and minimum-dual selections.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn

/-- Strict endpoint dominance prevents a totalised general extremum and a
totalised maximum-aggregation extremum from both equalling the middle reference. -/
theorem not_generalExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeastTotal stop b κ hε hε1 = midRef t ∨
        generalGreatestTotal stop b κ hε hε1 = midRef t) ∧
      (anyLeastTotal stop b κ hε hε1 = midRef t ∨
        anyGreatestTotal stop b κ hε hε1 = midRef t)) := by
  rw [generalLeastTotal_of_nonneg stop hb.le κ hε hε1,
    generalGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    anyLeastTotal_of_nonneg stop hb.le κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb.le κ hε hε1]
  exact not_generalExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

/-- Strict endpoint dominance prevents a totalised minimum-dual extremum and a
totalised maximum-aggregation extremum from both equalling the middle reference. -/
theorem not_dualExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeastTotal stop b κ hε hε1 = midRef t ∨
        dualGreatestTotal stop b κ hε hε1 = midRef t) ∧
      (anyLeastTotal stop b κ hε hε1 = midRef t ∨
        anyGreatestTotal stop b κ hε hε1 = midRef t)) := by
  rw [dualLeastTotal_of_nonneg stop hb.le κ hε hε1,
    dualGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    anyLeastTotal_of_nonneg stop hb.le κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb.le κ hε hε1]
  exact not_dualExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

/-- Through the totalised maximum-aggregation collapse, strict endpoint
dominance also separates the general and second-overseer totalised extrema at
the middle reference. -/
theorem not_generalExtremumTotal_and_secondExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeastTotal stop b κ hε hε1 = midRef t ∨
        generalGreatestTotal stop b κ hε hε1 = midRef t) ∧
      (generalLeastTotal (secondStop stop) b κ hε hε1 = midRef t ∨
        generalGreatestTotal (secondStop stop) b κ hε hε1 = midRef t)) := by
  rw [← anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1,
    ← anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
  exact not_generalExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

/-- The minimum-dual and second-overseer totalised extrema are likewise
separated at the middle reference by strict endpoint dominance. -/
theorem not_dualExtremumTotal_and_secondExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeastTotal stop b κ hε hε1 = midRef t ∨
        dualGreatestTotal stop b κ hε hε1 = midRef t) ∧
      (generalLeastTotal (secondStop stop) b κ hε hε1 = midRef t ∨
        generalGreatestTotal (secondStop stop) b κ hε hε1 = midRef t)) := by
  rw [← anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1,
    ← anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
  exact not_dualExtremumTotal_and_anyExtremumTotal_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

private theorem half_ne_of_explicitParRef {r a c t d e : ℝ}
    (hr : r = highRef a ∨ r = lowRef c ∨ r = midRef t ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    (1 / 2 : ℝ) ≠ r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · linarith [one_lt_highRef a]
  · linarith [lowRef_lt_neg_half c]
  · linarith [midRef_lt_half t]
  · linarith [one_lt_penaltyHighRef d]
  · linarith [penaltyLowRef_lt_neg_half e]

/-- At negative strength all eight totalised extrema default to `1 / 2`, so
none can equal any of the five explicit `Par` references. -/
theorem totalisedExtrema_ne_explicitParRef_of_strength_neg
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : b < 0)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {r a c t d e : ℝ}
    (hr : r = highRef a ∨ r = lowRef c ∨ r = midRef t ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    (generalLeastTotal stop b κ hε hε1 ≠ r ∧
      generalGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (anyLeastTotal stop b κ hε hε1 ≠ r ∧
      anyGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (dualLeastTotal stop b κ hε hε1 ≠ r ∧
      dualGreatestTotal stop b κ hε hε1 ≠ r) ∧
    (generalLeastTotal (secondStop stop) b κ hε hε1 ≠ r ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 ≠ r) := by
  have hr' : (1 / 2 : ℝ) ≠ r := half_ne_of_explicitParRef hr
  simp only [generalLeastTotal, generalGreatestTotal, anyLeastTotal, anyGreatestTotal,
    dualLeastTotal, dualGreatestTotal, dite_eq_right (not_le_of_gt hb)]
  exact ⟨⟨hr', hr'⟩, ⟨hr', hr'⟩, ⟨hr', hr'⟩, ⟨hr', hr'⟩⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

import Trial.Power.OwnReference.ParTotalAggregationSeparation
import Trial.Power.OwnReference.ParStrictFixedPointSeparationAboveHalf

/-!
# Totalised aggregation separation away from one half

The merged totalised extremum separation theorems are stated at the middle
`Par` reference.  The underlying fixed-point separation is in fact available
on both sides of `1 / 2`.  This file combines the two halves and transports
the result to all four totalised extremum pairs, including the second-overseer
selections through the endpoint-dominance collapse.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- Strict endpoint dominance separates the general and maximum-aggregation
fixed-point fibres at every point other than `1 / 2`. -/
theorem not_generalFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact not_generalFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxlt h0 h1 hstrict
  · exact not_generalFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxgt h0 h1 hstrict

/-- Strict endpoint dominance separates the minimum-dual and maximum-
aggregation fixed-point fibres at every point other than `1 / 2`. -/
theorem not_dualFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact not_dualFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxlt h0 h1 hstrict
  · exact not_dualFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxgt h0 h1 hstrict

/-- The two endpoint-dominance collapse classes have disjoint fixed-point
fibres at every point other than `1 / 2`. -/
theorem not_generalOrDual_and_secondOrAny_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((GeneralFixedPoint stop b κ ε x ∨ DualFixedPoint stop b κ ε x) ∧
      (SecondFixedPoint stop b κ ε x ∨ AnyFixedPoint stop b κ ε x)) := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact not_generalOrDual_and_secondOrAny_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxlt h0 h1 hstrict
  · exact not_generalOrDual_and_secondOrAny_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hxgt h0 h1 hstrict

private theorem not_extrema_eq_of_separated
    {P Q : ℝ → Prop} {L G L' G' x : ℝ}
    (hL : P L) (hG : P G) (hL' : Q L') (hG' : Q G')
    (hsep : ¬ (P x ∧ Q x)) :
    ¬ ((L = x ∨ G = x) ∧ (L' = x ∨ G' = x)) := by
  rintro ⟨hp, hq⟩
  apply hsep
  constructor
  · rcases hp with h | h
    · rw [← h]
      exact hL
    · rw [← h]
      exact hG
  · rcases hq with h | h
    · rw [← h]
      exact hL'
    · rw [← h]
      exact hG'

private theorem not_generalExtremumTotal_and_anyExtremumTotal_of_separated
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hsep : ¬ (GeneralFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x)) :
    ¬ ((generalLeastTotal stop b κ hε hε1 = x ∨
        generalGreatestTotal stop b κ hε hε1 = x) ∧
      (anyLeastTotal stop b κ hε hε1 = x ∨
        anyGreatestTotal stop b κ hε hε1 = x)) := by
  rw [generalLeastTotal_of_nonneg stop hb κ hε hε1,
    generalGreatestTotal_of_nonneg stop hb κ hε hε1,
    anyLeastTotal_of_nonneg stop hb κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb κ hε hε1]
  exact not_extrema_eq_of_separated
    (generalLeast_fixedPoint stop hb κ hε hε1)
    (generalGreatest_fixedPoint stop hb κ hε hε1)
    (anyLeast_fixedPoint stop hb κ hε hε1)
    (anyGreatest_fixedPoint stop hb κ hε hε1) hsep

private theorem not_dualExtremumTotal_and_anyExtremumTotal_of_separated
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hsep : ¬ (DualFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x)) :
    ¬ ((dualLeastTotal stop b κ hε hε1 = x ∨
        dualGreatestTotal stop b κ hε hε1 = x) ∧
      (anyLeastTotal stop b κ hε hε1 = x ∨
        anyGreatestTotal stop b κ hε hε1 = x)) := by
  rw [dualLeastTotal_of_nonneg stop hb κ hε hε1,
    dualGreatestTotal_of_nonneg stop hb κ hε hε1,
    anyLeastTotal_of_nonneg stop hb κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb κ hε hε1]
  exact not_extrema_eq_of_separated
    (dualLeast_fixedPoint stop hb κ hε hε1)
    (dualGreatest_fixedPoint stop hb κ hε hε1)
    (anyLeast_fixedPoint stop hb κ hε hε1)
    (anyGreatest_fixedPoint stop hb κ hε hε1) hsep

/-- At positive strength, strict endpoint dominance prevents a totalised
general extremum and a totalised maximum-aggregation extremum from both
equal any point other than `1 / 2`. -/
theorem not_generalExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeastTotal stop b κ hε hε1 = x ∨
        generalGreatestTotal stop b κ hε hε1 = x) ∧
      (anyLeastTotal stop b κ hε hε1 = x ∨
        anyGreatestTotal stop b κ hε hε1 = x)) := by
  refine not_generalExtremumTotal_and_anyExtremumTotal_of_separated
    stop hb.le κ hε hε1 (x := x) ?_
  exact not_generalFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict

/-- The totalised minimum-dual and maximum-aggregation extrema are likewise
separated at every point other than `1 / 2`. -/
theorem not_dualExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeastTotal stop b κ hε hε1 = x ∨
        dualGreatestTotal stop b κ hε hε1 = x) ∧
      (anyLeastTotal stop b κ hε hε1 = x ∨
        anyGreatestTotal stop b κ hε hε1 = x)) := by
  refine not_dualExtremumTotal_and_anyExtremumTotal_of_separated
    stop hb.le κ hε hε1 (x := x) ?_
  exact not_dualFixedPoint_and_anyFixedPoint_of_ne_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict

/-- Through the totalised maximum-aggregation collapse, strict endpoint
dominance separates the general and second-overseer totalised extrema away
from `1 / 2`. -/
theorem not_generalExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeastTotal stop b κ hε hε1 = x ∨
        generalGreatestTotal stop b κ hε hε1 = x) ∧
      (generalLeastTotal (secondStop stop) b κ hε hε1 = x ∨
        generalGreatestTotal (secondStop stop) b κ hε hε1 = x)) := by
  rw [← anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1,
    ← anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
  exact not_generalExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict

/-- The minimum-dual and second-overseer totalised extrema are also separated
at every point other than `1 / 2`. -/
theorem not_dualExtremumTotal_and_secondExtremumTotal_of_ne_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ≠ 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeastTotal stop b κ hε hε1 = x ∨
        dualGreatestTotal stop b κ hε hε1 = x) ∧
      (generalLeastTotal (secondStop stop) b κ hε hε1 = x ∨
        generalGreatestTotal (secondStop stop) b κ hε hε1 = x)) := by
  rw [← anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1,
    ← anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
      stop b κ hε hε1 h0 h1]
  exact not_dualExtremumTotal_and_anyExtremumTotal_of_ne_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict

end SafeAgents.Constrained.SwitchOwn.Aggregations

import Trial.Power.OwnReference.StrictAggregationDominance
import Trial.Power.OwnReference.ParBranchOrderRefinements

/-!
# Penalty-branch gaps and uniqueness after aggregation collapse

The active-penalty references are unit shifts of the original high and low
references.  This file records their remaining uniform separation bounds and
symmetry signs.  It also expresses uniqueness of the general, second-overseer,
maximum-aggregation, and minimum-dual fixed points by equality of the relevant
least and greatest fixed points.
-/

namespace SafeAgents.Constrained.ParOwnBranch

/-- Every penalised high reference exceeds every middle reference by more than
`1/2`. -/
theorem one_half_lt_penaltyHighRef_sub_midRef (a t : ℝ) :
    1 / 2 < penaltyHighRef a - midRef t := by
  linarith [one_lt_penaltyHighRef a, midRef_lt_half t]

/-- Every middle reference exceeds every penalised low reference by more than
`1/2`. -/
theorem one_half_lt_midRef_sub_penaltyLowRef (t a : ℝ) :
    1 / 2 < midRef t - penaltyLowRef a := by
  linarith [midRef_pos t, penaltyLowRef_lt_neg_half a]

/-- The original high and penalised low ranges are separated by more than
`3/2`. -/
theorem three_halves_lt_highRef_sub_penaltyLowRef (a b : ℝ) :
    3 / 2 < highRef a - penaltyLowRef b := by
  linarith [one_lt_highRef a, penaltyLowRef_lt_neg_half b]

/-- The penalised high and original low ranges are separated by more than
`3/2`. -/
theorem three_halves_lt_penaltyHighRef_sub_lowRef (a b : ℝ) :
    3 / 2 < penaltyHighRef a - lowRef b := by
  linarith [one_lt_penaltyHighRef a, lowRef_lt_neg_half b]

/-- The two penalised references have sum below `1/2` exactly when the sum of
their original strength parameters is below `-2`. -/
theorem penaltyHighRef_add_penaltyLowRef_lt_half_iff (a b : ℝ) :
    penaltyHighRef a + penaltyLowRef b < 1 / 2 ↔ a + b + 2 < 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    highRef_add_lowRef_lt_half_iff]
  constructor <;> intro h <;> linarith

/-- The two penalised references sum to `1/2` exactly when their original
strength parameters sum to `-2`. -/
theorem penaltyHighRef_add_penaltyLowRef_eq_half_iff (a b : ℝ) :
    penaltyHighRef a + penaltyLowRef b = 1 / 2 ↔ a + b + 2 = 0 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    highRef_add_lowRef_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- The two penalised references have sum above `1/2` exactly when the sum of
their original strength parameters is above `-2`. -/
theorem half_lt_penaltyHighRef_add_penaltyLowRef_iff (a b : ℝ) :
    1 / 2 < penaltyHighRef a + penaltyLowRef b ↔ 0 < a + b + 2 := by
  rw [penaltyHighRef_eq_highRef_add_one, penaltyLowRef_eq_lowRef_add_one,
    half_lt_highRef_add_lowRef_iff]
  constructor <;> intro h <;> linarith

end SafeAgents.Constrained.ParOwnBranch

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set

/-- For nonnegative strength, a general own-reference equation has a unique
fixed point exactly when its least and greatest fixed points coincide. -/
theorem existsUnique_generalFixedPoint_iff_generalLeast_eq_generalGreatest
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃! x, GeneralFixedPoint stop b κ ε x) ↔
      generalLeast stop hb κ hε hε1 = generalGreatest stop hb κ hε hε1 := by
  constructor
  · rintro ⟨x, hx, hunique⟩
    have hL : generalLeast stop hb κ hε hε1 = x :=
      hunique _ (generalLeast_fixedPoint stop hb κ hε hε1)
    have hG : generalGreatest stop hb κ hε hε1 = x :=
      hunique _ (generalGreatest_fixedPoint stop hb κ hε hε1)
    exact hL.trans hG.symm
  · intro heq
    refine ⟨generalLeast stop hb κ hε hε1,
      generalLeast_fixedPoint stop hb κ hε hε1, ?_⟩
    intro y hy
    apply le_antisymm
    · rw [heq]
      exact le_generalGreatest_of_fixedPoint stop hb κ hε hε1 hy
    · exact generalLeast_le_of_fixedPoint stop hb κ hε hε1 hy

/-- Uniqueness for the second overseer is equality of the least and greatest
fixed points of its auxiliary general-stop equation. -/
theorem existsUnique_secondFixedPoint_iff_generalLeast_secondStop_eq_generalGreatest_secondStop
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃! x, SecondFixedPoint stop b κ ε x) ↔
      generalLeast (secondStop stop) hb κ hε hε1 =
        generalGreatest (secondStop stop) hb κ hε hε1 := by
  rw [← existsUnique_generalFixedPoint_iff_generalLeast_eq_generalGreatest
    (secondStop stop) hb κ hε hε1]
  constructor
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (secondFixedPoint_iff_general stop b κ ε x).1 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (secondFixedPoint_iff_general stop b κ ε y).2 hy
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (secondFixedPoint_iff_general stop b κ ε x).2 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (secondFixedPoint_iff_general stop b κ ε y).1 hy

/-- Endpoint dominance transports the second-overseer uniqueness criterion to
the maximum aggregation, with no additional strictness hypothesis. -/
theorem existsUnique_anyFixedPoint_iff_generalLeast_secondStop_eq_generalGreatest_secondStop
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    (∃! x, AnyFixedPoint stop b κ ε x) ↔
      generalLeast (secondStop stop) hb κ hε hε1 =
        generalGreatest (secondStop stop) hb κ hε hε1 := by
  rw [existsUnique_anyFixedPoint_iff_existsUnique_secondFixedPoint_of_endpoint_le
      h0 h1 b κ ε,
    existsUnique_secondFixedPoint_iff_generalLeast_secondStop_eq_generalGreatest_secondStop
      stop hb κ hε hε1]

/-- Endpoint dominance transports the general uniqueness criterion to the
minimum-dual aggregation. -/
theorem existsUnique_dualFixedPoint_iff_generalLeast_eq_generalGreatest
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    (∃! x, DualFixedPoint stop b κ ε x) ↔
      generalLeast stop hb κ hε hε1 = generalGreatest stop hb κ hε hε1 := by
  rw [existsUnique_dualFixedPoint_iff_existsUnique_general_of_endpoint_le h0 h1 b κ ε,
    existsUnique_generalFixedPoint_iff_generalLeast_eq_generalGreatest stop hb κ hε hε1]

end SafeAgents.Constrained.SwitchOwn.Aggregations

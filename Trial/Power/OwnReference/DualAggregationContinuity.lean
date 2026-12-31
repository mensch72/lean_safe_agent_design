import Trial.Power.OwnReference.AnyAggregationContinuity
import Trial.Power.OwnReference.DualAggregationBranches

/-!
# One-sided continuity of extreme fixed points for the dual aggregation

The min-of-two-affines equation reduces on the unit interval to the general-stop
equation for `dualStop`.  We transport the general one-sided selection
regularity through that reduction, totalising both extrema by `1 / 2` at
negative strength just as for the other switch aggregations.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set Filter
open scoped Topology

/-- The least dual-aggregation fixed point, totalised by `1 / 2` at negative
strength. -/
noncomputable def dualLeastTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalLeastTotal (dualStop stop) b κ hε hε1

/-- The greatest dual-aggregation fixed point, totalised by `1 / 2` at negative
strength. -/
noncomputable def dualGreatestTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalGreatestTotal (dualStop stop) b κ hε hε1

theorem dualLeastTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualLeastTotal stop b κ hε hε1 = dualLeast stop hb κ hε hε1 := by
  change generalLeastTotal (dualStop stop) b κ hε hε1 =
    generalLeast (dualStop stop) hb κ hε hε1
  exact generalLeastTotal_of_nonneg (dualStop stop) hb κ hε hε1

theorem dualGreatestTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualGreatestTotal stop b κ hε hε1 = dualGreatest stop hb κ hε hε1 := by
  change generalGreatestTotal (dualStop stop) b κ hε hε1 =
    generalGreatest (dualStop stop) hb κ hε hε1
  exact generalGreatestTotal_of_nonneg (dualStop stop) hb κ hε hε1

/-- The auxiliary `dualStop` gap is nonpositive in the increasing orientation. -/
theorem dualStop_delta_nonpos_of_false_true (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan (dualStop stop) false))
        (gap κ ε (firstCan (dualStop stop) true)) (measure (dualStop stop) κ ε) x ≤ 0 := by
  intro x hx
  exact general_delta_nonpos_of_increasing (dualStop stop) κ hε hε1
    (by simpa using h0) (by simpa using h1) hx

/-- The auxiliary `dualStop` gap is nonnegative in the decreasing orientation. -/
theorem dualStop_delta_nonneg_of_true_false (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan (dualStop stop) false))
        (gap κ ε (firstCan (dualStop stop) true)) (measure (dualStop stop) κ ε) x := by
  intro x hx
  exact general_delta_nonneg_of_decreasing (dualStop stop) κ hε hε1
    (by simpa using h0) (by simpa using h1) hx

/-- In the increasing orientation the least dual selection is left-continuous
at every positive strength. -/
theorem continuousWithinAt_dualLeastTotal_left_of_false_true
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    ContinuousWithinAt (fun a : ℝ => dualLeastTotal stop a κ hε hε1) (Iio b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalLeastTotal (dualStop stop) a κ hε hε1) (Iio b) b
  exact continuousWithinAt_generalLeastTotal_left_of_nonpos (dualStop stop) κ hε hε1 hb
    (dualStop_delta_nonpos_of_false_true stop κ hε hε1 h0 h1)

/-- In the increasing orientation the greatest dual selection is right-continuous
at every nonnegative strength. -/
theorem continuousWithinAt_dualGreatestTotal_right_of_false_true
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    ContinuousWithinAt (fun a : ℝ => dualGreatestTotal stop a κ hε hε1) (Ioi b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalGreatestTotal (dualStop stop) a κ hε hε1) (Ioi b) b
  exact continuousWithinAt_generalGreatestTotal_right_of_nonpos (dualStop stop) κ hε hε1 hb
    (dualStop_delta_nonpos_of_false_true stop κ hε hε1 h0 h1)

/-- In the decreasing orientation the least dual selection is right-continuous
at every nonnegative strength. -/
theorem continuousWithinAt_dualLeastTotal_right_of_true_false
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) :
    ContinuousWithinAt (fun a : ℝ => dualLeastTotal stop a κ hε hε1) (Ioi b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalLeastTotal (dualStop stop) a κ hε hε1) (Ioi b) b
  exact continuousWithinAt_generalLeastTotal_right_of_nonneg (dualStop stop) κ hε hε1 hb
    (dualStop_delta_nonneg_of_true_false stop κ hε hε1 h0 h1)

/-- In the decreasing orientation the greatest dual selection is left-continuous
at every positive strength. -/
theorem continuousWithinAt_dualGreatestTotal_left_of_true_false
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) :
    ContinuousWithinAt (fun a : ℝ => dualGreatestTotal stop a κ hε hε1) (Iio b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalGreatestTotal (dualStop stop) a κ hε hε1) (Iio b) b
  exact continuousWithinAt_generalGreatestTotal_left_of_nonneg (dualStop stop) κ hε hε1 hb
    (dualStop_delta_nonneg_of_true_false stop κ hε hε1 h0 h1)

/-- With equal endpoint conjunctions the totalised least dual selection is
constant. -/
theorem dualLeastTotal_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualLeastTotal stop b κ hε hε1 = 1 / 2 := by
  by_cases hb : 0 ≤ b
  · rw [dualLeastTotal_of_nonneg stop hb κ hε hε1]
    exact dualLeast_eq_half_of_eq stop hb κ hε hε1 h
  · simp [dualLeastTotal, generalLeastTotal, hb]

/-- With equal endpoint conjunctions the totalised greatest dual selection is
constant. -/
theorem dualGreatestTotal_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  by_cases hb : 0 ≤ b
  · rw [dualGreatestTotal_of_nonneg stop hb κ hε hε1]
    exact dualGreatest_eq_half_of_eq stop hb κ hε hε1 h
  · simp [dualGreatestTotal, generalGreatestTotal, hb]

/-- With equal endpoint conjunctions the totalised least dual selection is
continuous everywhere, including at zero strength. -/
theorem continuousAt_dualLeastTotal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    ContinuousAt (fun a : ℝ => dualLeastTotal stop a κ hε hε1) b := by
  have heq : (fun a : ℝ => dualLeastTotal stop a κ hε hε1) = fun _ => (1 / 2 : ℝ) := by
    funext a
    exact dualLeastTotal_eq_half_of_eq stop a κ hε hε1 h
  rw [heq]
  exact continuous_const.continuousAt

/-- With equal endpoint conjunctions the totalised greatest dual selection is
continuous everywhere, including at zero strength. -/
theorem continuousAt_dualGreatestTotal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    ContinuousAt (fun a : ℝ => dualGreatestTotal stop a κ hε hε1) b := by
  have heq : (fun a : ℝ => dualGreatestTotal stop a κ hε hε1) = fun _ => (1 / 2 : ℝ) := by
    funext a
    exact dualGreatestTotal_eq_half_of_eq stop a κ hε hε1 h
  rw [heq]
  exact continuous_const.continuousAt

end SafeAgents.Constrained.SwitchOwn.Aggregations

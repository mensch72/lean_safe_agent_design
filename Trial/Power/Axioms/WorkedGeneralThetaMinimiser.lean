import Trial.Power.Axioms.TwoRatesGeneralMinimizerGlobal
import Trial.Power.Axioms.TwoRatesFixedStateGeneralGlobal
import Trial.Power.Axioms.TwoRoundMinimumValueAStatics

/-!
# A worked rational instance of the general-`θ` two-round minimiser at `θ = 3`

The general-`θ` two-round fixed-state minimiser is piecewise: either the
unconstrained stock-branch critical point `R / (1 + d)` with
`d = (g * (1 - a) ^ θ) ^ (θ + 1)⁻¹`, or the regime crossing `a * R`.
This file records two fully rational explicit instances at `θ = 3` and
`R = 1`, one in each regime.

* Critical regime: `a = 1/2`, `g = 8/81`. Then `C = 1/81`, `d = 1/3`, the
  minimiser is `3/4` and the value is `256/81`. This also evaluates the
  canonical two-round optimal loss `roundOptimalLoss 2 (1/2) (8/81) 3 1`.
* Crossing regime: `a = 4/5`, `g = 125/81`. Again `C = 1/81`, `d = 1/3`,
  but now `a * (1 + d) = 16/15 > 1`, so the minimiser is `4/5` and the
  value is `18125/5184`.

In the critical instance the universal lower bound
`(1 + d) ^ (θ + 1) / R ^ θ` is attained; in the crossing instance it is
strict (`256/81 < 18125/5184`), showing explicitly that the bound is tight
in one regime and loose in the other.
-/

namespace SafeAgents.TwoRates.WorkedThetaThree

open Set

/-- The fourth root of `1 / 81` is `1 / 3`, phrased for `twoRoundStockRoot`. -/
theorem twoRoundStockRoot_three_oneOverEightyOne :
    twoRoundStockRoot 3 (1/81 : ℝ) = 1/3 := by
  unfold twoRoundStockRoot
  have h4 : ((4 : ℝ))⁻¹ = (1 / 4 : ℝ) := by norm_num
  rw [show (3 : ℝ) + 1 = 4 by norm_num, h4]
  calc (1/81 : ℝ) ^ (1/4 : ℝ)
      = ((1/3 : ℝ) ^ (4 : ℝ)) ^ (1/4 : ℝ) := by norm_num [Real.rpow_natCast]
    _ = (1/3 : ℝ) ^ ((4 : ℝ) * (1/4 : ℝ)) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/3)]
    _ = (1/3 : ℝ) ^ (1 : ℝ) := by norm_num
    _ = 1/3 := by rw [Real.rpow_one]

/-! ## The critical-regime instance `a = 1/2`, `R = 1`, `g = 8/81`, `θ = 3` -/

/-- The stock-branch coefficient `g * (1 - a) ^ θ` equals `1 / 81`. -/
theorem critical_C : (8/81 : ℝ) * (1 - 1/2) ^ (3 : ℝ) = 1/81 := by
  norm_num [Real.rpow_natCast]

/-- The critical-point scale `d` at `a = 1/2`, `g = 8/81`, `θ = 3`. -/
theorem critical_root :
    twoRoundStockRoot 3 ((8/81 : ℝ) * (1 - 1/2) ^ (3 : ℝ)) = 1/3 := by
  rw [critical_C, twoRoundStockRoot_three_oneOverEightyOne]

/-- The critical regime condition `a * (1 + d) ≤ 1` holds with room to spare. -/
theorem critical_condition :
    (1/2 : ℝ) * (1 + twoRoundStockRoot 3
      ((8/81 : ℝ) * (1 - 1/2) ^ (3 : ℝ))) ≤ 1 := by
  rw [critical_root]
  norm_num

/-- The unconstrained critical point at this parameter tuple is `3 / 4`. -/
theorem critical_point :
    twoRoundStockCriticalPoint 3 ((8/81 : ℝ) * (1 - 1/2) ^ (3 : ℝ)) 1 = 3/4 := by
  unfold twoRoundStockCriticalPoint
  rw [critical_root]
  norm_num

/-- The fixed-state value at `x = 3 / 4` in the critical instance is `256 / 81`. -/
theorem critical_value :
    roundFixedStateValue 2 (1/2) 1 (3/4) (8/81) 3 = 256/81 := by
  have h := roundFixedStateValue_two_critical_eq_rpow
    (a := (1/2 : ℝ)) (R := 1) (g := (8/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    critical_condition
  rw [critical_point, critical_root] at h
  norm_num [Real.rpow_natCast] at h
  exact h

/-- `3 / 4` is a global minimiser on the feasible open interval `(0, 1)`. -/
theorem critical_isMinOn :
    IsMinOn (fun x => roundFixedStateValue 2 (1/2) 1 x (8/81) 3) (Ioo 0 1) (3/4) := by
  have h := roundFixedStateValue_two_isMinOn_critical_rpow
    (a := (1/2 : ℝ)) (R := 1) (g := (8/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    critical_condition
  rwa [critical_point] at h

/-- `3 / 4` is the unique minimiser in the critical instance. -/
theorem critical_eq_iff (x : ℝ) (hx : x ∈ Ioo 0 1) :
    roundFixedStateValue 2 (1/2) 1 x (8/81) 3 = 256/81 ↔ x = 3/4 := by
  have h := roundFixedStateValue_two_eq_critical_iff
    (a := (1/2 : ℝ)) (R := 1) (g := (8/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    critical_condition hx
  rw [critical_point, critical_root] at h
  norm_num [Real.rpow_natCast] at h
  exact h

/-- The packaged minimiser at the critical instance is `3 / 4`. -/
theorem critical_minimiser : twoRoundMinimizer (1/2) 1 (8/81) 3 = 3/4 := by
  unfold twoRoundMinimizer
  rw [ite_eq_left critical_condition]
  exact critical_point

/-- The packaged minimum value at the critical instance is `256 / 81`. -/
theorem critical_minimumValue :
    twoRoundMinimumValue (1/2) 1 (8/81) 3 = 256/81 := by
  unfold twoRoundMinimumValue
  rw [ite_eq_left critical_condition, critical_root]
  norm_num [Real.rpow_natCast]

/-- The canonical two-round optimal loss at the critical instance is `256 / 81`. -/
theorem critical_roundOptimalLoss :
    roundOptimalLoss 2 (1/2) (8/81) 3 1 = 256/81 := by
  have h := twoRoundMinimumValue_eq_roundOptimalLoss
    (a := (1/2 : ℝ)) (R := 1) (g := (8/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← h]
  exact critical_minimumValue

/-! ## The crossing-regime instance `a = 4/5`, `R = 1`, `g = 125/81`, `θ = 3` -/

/-- The stock-branch coefficient `g * (1 - a) ^ θ` again equals `1 / 81`. -/
theorem cross_C : (125/81 : ℝ) * (1 - 4/5) ^ (3 : ℝ) = 1/81 := by
  norm_num [Real.rpow_natCast]

/-- The critical-point scale `d` at `a = 4/5`, `g = 125/81`, `θ = 3`. -/
theorem cross_root :
    twoRoundStockRoot 3 ((125/81 : ℝ) * (1 - 4/5) ^ (3 : ℝ)) = 1/3 := by
  rw [cross_C, twoRoundStockRoot_three_oneOverEightyOne]

/-- The crossing regime condition `1 ≤ a * (1 + d)` holds strictly. -/
theorem cross_condition :
    1 ≤ (4/5 : ℝ) * (1 + twoRoundStockRoot 3
      ((125/81 : ℝ) * (1 - 4/5) ^ (3 : ℝ))) := by
  rw [cross_root]
  norm_num

/-- The critical regime condition `a * (1 + d) ≤ 1` fails. -/
theorem cross_not_condition :
    ¬ ((4/5 : ℝ) * (1 + twoRoundStockRoot 3
      ((125/81 : ℝ) * (1 - 4/5) ^ (3 : ℝ))) ≤ 1) := by
  rw [cross_root]
  norm_num

/-- The fixed-state value at the crossing `x = 4 / 5` is `18125 / 5184`. -/
theorem cross_value :
    roundFixedStateValue 2 (4/5) 1 (4/5) (125/81) 3 = 18125/5184 := by
  have h := roundFixedStateValue_two_cross_value
    (a := (4/5 : ℝ)) (R := 1) (g := (125/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg : (4/5 : ℝ) ^ (-(3 : ℝ)) = ((4/5 : ℝ) ^ (3 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  rw [show (4/5 : ℝ) * 1 = 4/5 by norm_num] at h
  rw [h, hneg]
  norm_num [Real.rpow_natCast]

/-- `4 / 5` is a global minimiser on the feasible open interval `(0, 1)`. -/
theorem cross_isMinOn :
    IsMinOn (fun x => roundFixedStateValue 2 (4/5) 1 x (125/81) 3) (Ioo 0 1) (4/5) := by
  have h := roundFixedStateValue_two_isMinOn_cross_rpow
    (a := (4/5 : ℝ)) (R := 1) (g := (125/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cross_condition
  simpa using h

/-- `4 / 5` is the unique minimiser in the crossing instance. -/
theorem cross_eq_iff (x : ℝ) (hx : x ∈ Ioo 0 1) :
    roundFixedStateValue 2 (4/5) 1 x (125/81) 3 = 18125/5184 ↔ x = 4/5 := by
  have h := roundFixedStateValue_two_eq_cross_iff
    (a := (4/5 : ℝ)) (R := 1) (g := (125/81 : ℝ)) (θ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cross_condition hx
  rw [show (4/5 : ℝ) * 1 = 4/5 by norm_num] at h
  have hneg : (4/5 : ℝ) ^ (-(3 : ℝ)) = ((4/5 : ℝ) ^ (3 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  norm_num [Real.rpow_natCast, hneg] at h
  exact h

/-- The packaged minimiser at the crossing instance is `4 / 5`. -/
theorem cross_minimiser : twoRoundMinimizer (4/5) 1 (125/81) 3 = 4/5 := by
  unfold twoRoundMinimizer
  rw [ite_eq_right cross_not_condition]
  norm_num

/-- The packaged minimum value at the crossing instance is `18125 / 5184`. -/
theorem cross_minimumValue :
    twoRoundMinimumValue (4/5) 1 (125/81) 3 = 18125/5184 := by
  unfold twoRoundMinimumValue
  rw [ite_eq_right cross_not_condition]
  have hneg : (4/5 : ℝ) ^ (-(3 : ℝ)) = ((4/5 : ℝ) ^ (3 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  rw [hneg]
  norm_num [Real.rpow_natCast]

/-- The universal lower bound is strict at the crossing instance:
`256 / 81 < 18125 / 5184`. -/
theorem cross_lower_bound_strict :
    (1 + twoRoundStockRoot 3 ((125/81 : ℝ) * (1 - 4/5) ^ (3 : ℝ))) ^ ((3 : ℝ) + 1) /
        (1 : ℝ) ^ (3 : ℝ) < 18125/5184 := by
  rw [cross_root]
  norm_num [Real.rpow_natCast]

end SafeAgents.TwoRates.WorkedThetaThree

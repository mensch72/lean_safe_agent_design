import Trial.Power.Axioms.TwoRatesFixedStateBoundary

/-!
# The fixed-stock two-round value is not globally monotone in the initial count

At `a = 1/2`, `R = 2`, `g = 1/4` and `θ = 1`, the value decreases on the
step-limited branch but increases again near the stock feasibility boundary.
Three exact evaluations therefore refute both global monotonicity directions
on the feasible open interval.
-/

namespace SafeAgents.TwoRates

/-- The exact two-round value at the step-limited point `x = 1/2`. -/
theorem roundFixedStateValue_two_stepLimited_half_value :
    roundFixedStateValue 2 (1 / 2) 2 (1 / 2) (1 / 4) 1 = 9 / 4 := by
  rw [roundFixedStateValue_two_eq_of_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg_one, Real.rpow_one]

/-- The exact two-round value at the stock-limited point `x = 3/2`. -/
theorem roundFixedStateValue_two_stockLimited_threeHalves_value :
    roundFixedStateValue 2 (1 / 2) 2 (3 / 2) (1 / 4) 1 = 11 / 12 := by
  rw [roundFixedStateValue_two_eq_of_ge (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg_one, Real.rpow_one]

/-- The exact two-round value at the later stock-limited point `x = 7/4`. -/
theorem roundFixedStateValue_two_stockLimited_sevenQuarters_value :
    roundFixedStateValue 2 (1 / 2) 2 (7 / 4) (1 / 4) 1 = 15 / 14 := by
  rw [roundFixedStateValue_two_eq_of_ge (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg_one, Real.rpow_one]

/-- The value strictly increases between these two feasible initial counts. -/
theorem roundFixedStateValue_two_stockLimited_explicit_increase :
    roundFixedStateValue 2 (1 / 2) 2 (3 / 2) (1 / 4) 1 <
      roundFixedStateValue 2 (1 / 2) 2 (7 / 4) (1 / 4) 1 := by
  rw [roundFixedStateValue_two_stockLimited_threeHalves_value,
    roundFixedStateValue_two_stockLimited_sevenQuarters_value]
  norm_num

/-- Global monotonicity in the initial count fails at fixed stock: the value
first decreases from `x = 1/2` to `x = 3/2`. -/
theorem not_monotoneOn_roundFixedStateValue_two_fixed_stock :
    ¬ MonotoneOn
      (fun x : ℝ => roundFixedStateValue 2 (1 / 2) 2 x (1 / 4) 1)
      (Set.Ioo 0 2) := by
  intro h
  have hle := h (show (1 / 2 : ℝ) ∈ Set.Ioo 0 2 by norm_num)
    (show (3 / 2 : ℝ) ∈ Set.Ioo 0 2 by norm_num) (by norm_num)
  dsimp only at hle
  rw [roundFixedStateValue_two_stepLimited_half_value,
    roundFixedStateValue_two_stockLimited_threeHalves_value] at hle
  norm_num at hle

/-- Global antitonicity in the initial count also fails at fixed stock: the
value increases from `x = 3/2` to `x = 7/4`. -/
theorem not_antitoneOn_roundFixedStateValue_two_fixed_stock :
    ¬ AntitoneOn
      (fun x : ℝ => roundFixedStateValue 2 (1 / 2) 2 x (1 / 4) 1)
      (Set.Ioo 0 2) := by
  intro h
  have hle := h (show (3 / 2 : ℝ) ∈ Set.Ioo 0 2 by norm_num)
    (show (7 / 4 : ℝ) ∈ Set.Ioo 0 2 by norm_num) (by norm_num)
  dsimp only at hle
  rw [roundFixedStateValue_two_stockLimited_threeHalves_value,
    roundFixedStateValue_two_stockLimited_sevenQuarters_value] at hle
  norm_num at hle

end SafeAgents.TwoRates

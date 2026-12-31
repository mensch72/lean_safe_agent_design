import Trial.Power.DecisionAhead

namespace SafeAgents.ByHandChecks

/-- X178: the root-mean-square error for `n = 100` and `δ = 1/1000`. -/
theorem x178_sqrt : Real.sqrt 100 * (1 / 1000 : ℝ) = 1 / 100 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- X178: `Δ = 1 - (1 - δ)^n` rounds to `0.095` at three decimal places. -/
theorem x178_delta_round :
    945 / 10000 ≤ 1 - (1 - 1 / 1000 : ℝ) ^ 100 ∧
      1 - (1 - 1 / 1000 : ℝ) ^ 100 < 955 / 10000 := by
  norm_num

/-- X250: the cost ratio caused by one day in an even ten-year life. -/
theorem x250_cost_ratio : (1 + 1 / 3650 : ℝ) = 3651 / 3650 := by
  norm_num

/-- X250: the worse action's relative probability drop, in percent, rounds to `0.3`
 at one decimal place. -/
theorem x250_relative_drop_round :
    1 / 4 ≤ 100 * (1 - (3650 / 3651 : ℝ) ^ 10) ∧
      100 * (1 - (3650 / 3651 : ℝ) ^ 10) < 7 / 20 := by
  norm_num

/-- The two costs in the even-life example, normalised so that the better cost is one. -/
private noncomputable def eveningCost : Bool → ℝ
  | false => 1
  | true => 3651 / 3650

private lemma eveningMenu : IsMenu costs [false, true] eveningCost := by
  refine ⟨by simp, by simp, ?_⟩
  intro a _
  cases a <;> exact Set.mem_Ioi.2 (by norm_num [eveningCost])

/-- X250, using `powerLaw_odds`: with `β / η = 10`, the better action's probability
 is `(1 + 1/3650)^10` times the worse action's probability. -/
theorem x250_powerLaw_odds :
    actProb (powerLaw 10) [false, true] eveningCost false =
      (3651 / 3650 : ℝ) ^ 10 * actProb (powerLaw 10) [false, true] eveningCost true := by
  calc
    actProb (powerLaw 10) [false, true] eveningCost false =
        (eveningCost true / eveningCost false) ^ (10 : ℝ) *
          actProb (powerLaw 10) [false, true] eveningCost true :=
      powerLaw_odds 10 eveningMenu (by simp) (by simp)
    _ = (3651 / 3650 : ℝ) ^ 10 *
          actProb (powerLaw 10) [false, true] eveningCost true := by
      norm_num [eveningCost, Real.rpow_natCast]

end SafeAgents.ByHandChecks

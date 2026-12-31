import Trial.Power.RemarksLevels
import Trial.Power.DecisionAhead

namespace SafeAgents.ByHandChecks

open SafeAgents.Remarks

/-- X273: the volume-one door in `parts/07-main.tex`. -/
theorem X273_volume_one : termReal 2 1 (9 / 10) = 81 / 100 := by
  norm_num [termReal, Real.rpow_natCast, Real.rpow_neg, Real.rpow_one]

/-- X273: the volume-two door in `parts/07-main.tex`. -/
theorem X273_volume_two : termReal 2 2 (9 / 10) = 81 / 200 := by
  norm_num [termReal, Real.rpow_natCast, Real.rpow_neg, Real.rpow_one]

/-- X265: ten per eight hours, with times measured in seconds. -/
theorem X265_exponent : (7200 * (10 / 28800) : ℝ) = 5 / 2 := by
  norm_num

/-- X265: the exponential bound, proved from a Taylor lower bound at `1/2`
and the standard rational lower bound for `exp 1`. -/
theorem X265_exp_bound : Real.exp (-(5 / 2)) < 83 / 1000 := by
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  have hlow := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ] at hlow
  have hHalf : (41 / 25 : ℝ) < Real.exp (1 / 2) := by linarith
  have hsplit : Real.exp (5 / 2) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
    rw [show (5 / 2 : ℝ) = 1 + 1 + 1 / 2 by norm_num, Real.exp_add, Real.exp_add]
  have hlarge : (1000 / 83 : ℝ) < Real.exp (5 / 2) := by
    rw [hsplit]
    calc
      (1000 / 83 : ℝ) < 2.7182818283 * 2.7182818283 * (41 / 25) := by norm_num
      _ < Real.exp 1 * Real.exp 1 * Real.exp (1 / 2) := by
        gcongr
        · exact Real.exp_one_gt_d9
        · exact Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_eq_one_div,
    div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1000)]
  have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 83)).1 hlarge
  nlinarith

/-- A strict lower bound for a base-two logarithm from a strict whole-power
bound. This is the strict counterpart of `SafeAgents.Remarks.logb_between`. -/
theorem logb_lower_strict {x : ℝ} (hx : 0 < x) {n p : ℕ} (hn : 0 < n)
    (h : (2 : ℝ) ^ p < x ^ n) : (p : ℝ) / n < Real.logb 2 x := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : Real.logb 2 (x ^ n) = n * Real.logb 2 x := Real.logb_pow 2 x n
  have e2 : ∀ m : ℕ, Real.logb 2 ((2 : ℝ) ^ m) = m := fun m => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [div_lt_iff₀ n0, mul_comm, ← e, ← e2 p]
  exact Real.logb_lt_logb one_lt_two (by positivity) h

/-- X109: the expression obtained by substituting `ζ = 2`, `n = 10` and
`δ = 1/10` into the bound in `lacking_fixed`. -/
theorem X109_expression :
    10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 = 5 * Real.logb 2 (10 / 9) := by
  have h : (1 / (1 - 1 / 10) : ℝ) = 10 / 9 := by norm_num
  rw [h]
  ring

/-- X109: the claimed `0.77` upper bound is valid. -/
theorem X109_upper :
    10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 < 77 / 100 := by
  rw [X109_expression]
  obtain ⟨hl, hu⟩ := logb_between (x := (10 / 9 : ℝ)) (n := 65) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hu
  linarith

/-- X109: the value is strictly above `0.76`, so the paper's unqualified
"at most 0.76" needs correction. -/
theorem X109_above_076 :
    76 / 100 < 10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 := by
  rw [X109_expression]
  have hl : (19 / 125 : ℝ) < Real.logb 2 (10 / 9) :=
    logb_lower_strict (by norm_num) (by norm_num) (by norm_num)
  norm_num at hl
  linarith

/-- X109: in particular, the proposed strict bound `< 0.76` is false. -/
theorem X109_not_below_076 :
    ¬ (10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 < 76 / 100) :=
  not_lt_of_ge X109_above_076.le

/-- X178: the root-mean-square scale in `parts/10-behaviour.tex`. -/
theorem X178_root_scale : Real.sqrt 100 * (1 / 1000) = 1 / 100 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- X178: `Δ = 1 - (1 - δ)^n` lies in the interval of numbers that round to
`0.095` at three decimal places. -/
theorem X178_delta_rounding :
    189 / 2000 < 1 - (1 - (1 / 1000 : ℝ)) ^ 100 ∧
      1 - (1 - (1 / 1000 : ℝ)) ^ 100 < 191 / 2000 := by
  constructor <;> norm_num

/-- X250: the common-cost factor for one doubled day in ten years. -/
theorem X250_cost_factor : (1 + 1 / 3650 : ℝ) = 3651 / 3650 := by
  norm_num

end SafeAgents.ByHandChecks

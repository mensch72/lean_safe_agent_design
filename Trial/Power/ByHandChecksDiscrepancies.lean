import Mathlib

namespace SafeAgents.ByHandChecks

/-- The precise X109 expression and its exponential certificates. -/
private lemma x109_log_lower :
    (105359 / 1000000 : ℝ) < Real.log (10 / 9) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10 / 9)).2
  have h := Real.exp_bound (x := (105359 / 1000000 : ℝ))
    (by norm_num [abs_of_nonneg]) (n := 6) (by norm_num)
  have h' := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h'
  linarith

private lemma x109_log_upper :
    Real.log (10 / 9) < (1067 / 10000 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10 / 9)).2
  have h := Real.exp_bound (x := (1067 / 10000 : ℝ))
    (by norm_num [abs_of_nonneg]) (n := 6) (by norm_num)
  have h' := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h'
  linarith

/-- X109's value is strictly greater than `0.76`; the unqualified claim
"at most 0.76 bits" is therefore false as an exact inequality. -/
theorem X109_76_lt :
    (76 / 100 : ℝ) < 10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 := by
  have e : 10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 =
      5 * Real.log (10 / 9) / Real.log 2 := by
    norm_num [Real.logb] <;> ring
  rw [e, lt_div_iff₀ (Real.log_pos one_lt_two)]
  linarith [x109_log_lower, Real.log_two_lt_d9]

/-- The corrected strict bound for X109 is `< 0.77`. -/
theorem X109_lt_77 :
    10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 < (77 / 100 : ℝ) := by
  have e : 10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 =
      5 * Real.log (10 / 9) / Real.log 2 := by
    norm_num [Real.logb] <;> ring
  rw [e, div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith [x109_log_upper, Real.log_two_gt_d9]

/-- In particular, the paper's exact "at most 0.76" reading is false. -/
theorem X109_not_at_most_76 :
    ¬10 * Real.logb 2 (1 / (1 - 1 / 10)) / 2 ≤ (76 / 100 : ℝ) :=
  not_le_of_gt X109_76_lt

/-- The logarithmic bound displayed before the X121 sentence really is below
`0.002`; this is the expression computed by `check_numbers.py`. -/
theorem X121_displayed_log_bound_lt_002 :
    Real.logb 2 (1 + (1 + 1 / 10) / (1 - 1 / 10) * (1 / 1000)) <
      (2 / 1000 : ℝ) := by
  rw [Real.logb, div_lt_iff₀ (Real.log_pos one_lt_two)]
  have h := Real.log_le_sub_one_of_pos
    (x := (1 + (1 + 1 / 10) / (1 - 1 / 10) * (1 / 1000) : ℝ)) (by norm_num)
  norm_num at h ⊢
  linarith [Real.log_two_gt_d9]

/-- By contrast, the first correction term in `Hierarchy.rateL_le_mean_rate`,
at `ζ = ξ = η = 1`, `δ = 1/10`, and `λ * ℓ₀ = 1000`, is strictly above
`0.002`.  Thus that theorem is not the source of the displayed `0.002`. -/
theorem X121_rateL_bound_gt_002 :
    (2 / 1000 : ℝ) <
      2 * (1 - 1 / 10 : ℝ) ^ (-(4 : ℝ)) / (1000 * Real.log 2) := by
  have hpow : (1 - 1 / 10 : ℝ) ^ (-(4 : ℝ)) = (10 / 9 : ℝ) ^ 4 := by
    rw [show -(4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hpow, lt_div_iff₀ (mul_pos (by norm_num) (Real.log_pos one_lt_two))]
  nlinarith [Real.log_two_lt_d9]

end SafeAgents.ByHandChecks

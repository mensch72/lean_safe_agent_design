import Mathlib.Analysis.SpecialFunctions.Log.Base

open Finset
open scoped BigOperators Nat

namespace SafeAgents.ByHandChecks

/-- Write a rational real power as an integer power followed by an inverse natural power. -/
lemma rpow_div_natCast {b : ℝ} (hb : 0 ≤ b) (m n : ℕ) :
    b ^ ((m : ℝ) / (n : ℝ)) = (b ^ m) ^ (n : ℝ)⁻¹ := by
  rw [div_eq_mul_inv, Real.rpow_mul hb, Real.rpow_natCast]

/-- An exact integer-power certificate for an upper bound on a logarithm. -/
lemma logb_lt_div_of_pow_lt {b x : ℝ} (hb : 1 < b) (hx : 0 < x)
    {m n : ℕ} (hn : 0 < n) (h : x ^ n < b ^ m) :
    Real.logb b x < (m : ℝ) / (n : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow hb hx, rpow_div_natCast (zero_le_one.trans hb.le)]
  apply (Real.lt_rpow_inv_iff_of_pos hx.le (by positivity) (by exact_mod_cast hn)).2
  simpa only [Real.rpow_natCast] using h

/-- An exact integer-power certificate for a lower bound on a logarithm. -/
lemma div_lt_logb_of_pow_lt {b x : ℝ} (hb : 1 < b) (hx : 0 < x)
    {m n : ℕ} (hn : 0 < n) (h : b ^ m < x ^ n) :
    (m : ℝ) / (n : ℝ) < Real.logb b x := by
  rw [Real.lt_logb_iff_rpow_lt hb hx, rpow_div_natCast (zero_le_one.trans hb.le)]
  apply (Real.rpow_inv_lt_iff_of_pos (by positivity) hx.le (by exact_mod_cast hn)).2
  simpa only [Real.rpow_natCast] using h

/-- A finite Taylor sum gives an upper bound for `exp (-x)` by reciprocation. -/
lemma exp_neg_lt_inv_of_taylor_gt {x C : ℝ} (hx : 0 ≤ x) (hC : 0 < C) (n : ℕ)
    (h : C < ∑ i ∈ range n, x ^ i / (Nat.factorial i : ℝ)) :
    Real.exp (-x) < C⁻¹ := by
  rw [Real.exp_neg]
  apply (inv_lt_inv₀ (Real.exp_pos x) hC).2
  exact h.trans_le (Real.sum_le_exp_of_nonneg hx n)

/-- X265: the exponent in `Ramp.Street.corner_careful` at `b = 10 / 28800`. -/
theorem x265_exponent : 7200 * (10 / 28800 : ℝ) = 5 / 2 := by
  norm_num

/-- X265: the exponential numerical bound used in the paper. -/
theorem x265_exp_bound : Real.exp (-(5 / 2 : ℝ)) < 83 / 1000 := by
  have hsum : (1000 / 83 : ℝ) <
      ∑ i ∈ range 8, (5 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := exp_neg_lt_inv_of_taylor_gt (x := (5 / 2 : ℝ)) (C := (1000 / 83 : ℝ))
    (by norm_num) (by norm_num) 8 hsum
  norm_num at h ⊢
  exact h

/-- X109: the exact bound is strictly below `0.77` bits. -/
theorem x109_lt_77 : 10 * Real.logb 2 (1 / (1 - 1 / 10 : ℝ)) / 2 < 77 / 100 := by
  have harg : (1 / (1 - 1 / 10 : ℝ)) = 10 / 9 := by norm_num
  rw [harg]
  have hlog : Real.logb 2 (10 / 9 : ℝ) < (2 : ℝ) / 13 := by
    apply logb_lt_div_of_pow_lt (by norm_num) (by norm_num) (m := 2) (n := 13) (by norm_num)
    norm_num [div_pow]
  linarith

/-- X109: the exact bound is strictly above `0.76` bits, so the paper's rounded
claim “at most 0.76” needs correction. -/
theorem x109_gt_76 : 76 / 100 < 10 * Real.logb 2 (1 / (1 - 1 / 10 : ℝ)) / 2 := by
  have harg : (1 / (1 - 1 / 10 : ℝ)) = 10 / 9 := by norm_num
  rw [harg]
  have hlog : (19 : ℝ) / 125 < Real.logb 2 (10 / 9 : ℝ) := by
    apply div_lt_logb_of_pow_lt (by norm_num) (by norm_num) (m := 19) (n := 125) (by norm_num)
    norm_num [div_pow]
  linarith

/-- X109: in particular, the proposed strict inequality `< 76 / 100` is false. -/
theorem x109_not_lt_76 : ¬ (10 * Real.logb 2 (1 / (1 - 1 / 10 : ℝ)) / 2 < 76 / 100) :=
  not_lt_of_ge x109_gt_76.le

end SafeAgents.ByHandChecks

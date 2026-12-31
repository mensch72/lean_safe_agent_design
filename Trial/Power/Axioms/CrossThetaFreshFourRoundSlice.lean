import Trial.Power.Axioms.CrossThetaSuffixUse

/-!
# Cross-discount comparisons on a fresh four-round rational slice

This file develops cross-exponent comparison laws on a fresh rational slice:
`a = 63/64`, `g = 1/64`, horizon `K = 4`, and exponents `θ ∈ {1, 2, 5}`.
Here `1 - a = g`, so `roundC0 = 1` for every exponent, and the no-ban
threshold is strict.  The interior ratios are `k = 1/8, 1/4, 1/2`.
Proper prefix use strictly decreases along `1 → 2 → 5`, proper suffix use
strictly increases, and the dated-use order changes sign at the middle dates.
-/

namespace SafeAgents.TwoRates.CrossThetaFreshSlice

open Finset
open SafeAgents.TwoRates.CrossThetaSuffixUse

/-! ### Rational exponents and normalisation on the fresh slice -/

theorem k_fresh_one : roundK (1 / 64 : ℝ) 1 = 1 / 8 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 8 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem k_fresh_two : roundK (1 / 64 : ℝ) 2 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 3)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem k_fresh_five : roundK (1 / 64 : ℝ) 5 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 6)
    (by norm_num) (by norm_num)) using 1
  norm_num

theorem c0_fresh_one : roundC0 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 = 1 := by
  unfold roundC0
  norm_num

theorem c0_fresh_two : roundC0 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 = 1 := by
  unfold roundC0
  norm_num

theorem c0_fresh_five : roundC0 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 = 1 := by
  unfold roundC0
  norm_num

theorem D_fresh_one : roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 = 4169 / 4096 := by
  unfold roundD
  rw [c0_fresh_one, k_fresh_one]
  norm_num [geomSum, Finset.sum_range_succ]

theorem D_fresh_two : roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 = 1045 / 1024 := by
  unfold roundD
  rw [c0_fresh_two, k_fresh_two]
  norm_num [geomSum, Finset.sum_range_succ]

theorem D_fresh_five : roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 = 263 / 256 := by
  unfold roundD
  rw [c0_fresh_five, k_fresh_five]
  norm_num [geomSum, Finset.sum_range_succ]


/-! ### The no-ban regime on the fresh slice -/

theorem threshold_fresh_one :
    (63 / 64 : ℝ) + (1 / 64 : ℝ) * (63 / 64 : ℝ) ^ ((1 : ℝ) + 1) < 1 := by
  norm_num [Real.rpow_two]

theorem threshold_fresh_two :
    (63 / 64 : ℝ) + (1 / 64 : ℝ) * (63 / 64 : ℝ) ^ ((2 : ℝ) + 1) < 1 := by
  norm_num [Real.rpow_natCast]

theorem threshold_fresh_five :
    (63 / 64 : ℝ) + (1 / 64 : ℝ) * (63 / 64 : ℝ) ^ ((5 : ℝ) + 1) < 1 := by
  norm_num [Real.rpow_natCast]

theorem ban_fresh_one : roundOptimalBan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_fresh_one

theorem ban_fresh_two : roundOptimalBan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_fresh_two

theorem ban_fresh_five : roundOptimalBan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_fresh_five

theorem plan_fresh_one :
    roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 =
      roundCandV 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 := by
  unfold roundOptimalPlan
  rw [ban_fresh_one]
  exact roundBanCandV_zero 4 _ _ _ _ (by norm_num)

theorem plan_fresh_two :
    roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 =
      roundCandV 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 := by
  unfold roundOptimalPlan
  rw [ban_fresh_two]
  exact roundBanCandV_zero 4 _ _ _ _ (by norm_num)

theorem plan_fresh_five :
    roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 =
      roundCandV 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 := by
  unfold roundOptimalPlan
  rw [ban_fresh_five]
  exact roundBanCandV_zero 4 _ _ _ _ (by norm_num)

/-! ### Dated use at unit stock -/

theorem use_fresh_one_zero :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 0 =
      64 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundUse, roundCandV, D_fresh_one, c0_fresh_one, k_fresh_one]

theorem use_fresh_one_one :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 =
      3592 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundUse, roundCandV, D_fresh_one, c0_fresh_one, k_fresh_one]

theorem use_fresh_one_two :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 2 =
      449 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundUse, roundCandV, D_fresh_one, c0_fresh_one, k_fresh_one]

theorem use_fresh_one_three :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 3 =
      64 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundUse, roundCandV, D_fresh_one, c0_fresh_one, k_fresh_one]

theorem use_fresh_two_zero :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 0 =
      16 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundUse, roundCandV, D_fresh_two, c0_fresh_two, k_fresh_two]

theorem use_fresh_two_one :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 =
      772 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundUse, roundCandV, D_fresh_two, c0_fresh_two, k_fresh_two]

theorem use_fresh_two_two :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 2 =
      193 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundUse, roundCandV, D_fresh_two, c0_fresh_two, k_fresh_two]

theorem use_fresh_two_three :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 3 =
      64 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundUse, roundCandV, D_fresh_two, c0_fresh_two, k_fresh_two]

theorem use_fresh_five_zero :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 0 =
      4 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundUse, roundCandV, D_fresh_five, c0_fresh_five, k_fresh_five]

theorem use_fresh_five_one :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 1 =
      130 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundUse, roundCandV, D_fresh_five, c0_fresh_five, k_fresh_five]

theorem use_fresh_five_two :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 2 =
      65 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundUse, roundCandV, D_fresh_five, c0_fresh_five, k_fresh_five]

theorem use_fresh_five_three :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 3 =
      64 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundUse, roundCandV, D_fresh_five, c0_fresh_five, k_fresh_five]


/-! ### Proper prefix use at unit stock -/

theorem prefix_fresh_one_one :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 = 64 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_one, c0_fresh_one, k_fresh_one]

theorem prefix_fresh_one_two :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 2 = 3656 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_one, c0_fresh_one, k_fresh_one]

theorem prefix_fresh_one_three :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 3 = 4105 / 4169 := by
  rw [plan_fresh_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_one, c0_fresh_one, k_fresh_one]

theorem prefix_fresh_one_four :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 4 = 1 := by
  rw [plan_fresh_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_one, c0_fresh_one, k_fresh_one]

theorem prefix_fresh_two_one :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 = 16 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_two, c0_fresh_two, k_fresh_two]

theorem prefix_fresh_two_two :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 2 = 788 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_two, c0_fresh_two, k_fresh_two]

theorem prefix_fresh_two_three :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 3 = 981 / 1045 := by
  rw [plan_fresh_two]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_two, c0_fresh_two, k_fresh_two]

theorem prefix_fresh_two_four :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 4 = 1 := by
  rw [plan_fresh_two]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_two, c0_fresh_two, k_fresh_two]

theorem prefix_fresh_five_one :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 1 = 4 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_five, c0_fresh_five, k_fresh_five]

theorem prefix_fresh_five_two :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 2 = 134 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_five, c0_fresh_five, k_fresh_five]

theorem prefix_fresh_five_three :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 3 = 199 / 263 := by
  rw [plan_fresh_five]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_five, c0_fresh_five, k_fresh_five]

theorem prefix_fresh_five_four :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 4 = 1 := by
  rw [plan_fresh_five]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_fresh_five, c0_fresh_five, k_fresh_five]

/-! ### Proper suffix use at unit stock -/

theorem suffix_fresh_one_one :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 4 = 4105 / 4169 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_one_one]
  norm_num

theorem suffix_fresh_one_two :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 2 4 = 513 / 4169 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_one_two]
  norm_num

theorem suffix_fresh_one_three :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 3 4 = 64 / 4169 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_one_three]
  norm_num

theorem suffix_fresh_two_one :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 4 = 1029 / 1045 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_two_one]
  norm_num

theorem suffix_fresh_two_two :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 2 4 = 257 / 1045 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_two_two]
  norm_num

theorem suffix_fresh_two_three :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 3 4 = 64 / 1045 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_two_three]
  norm_num

theorem suffix_fresh_five_one :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 1 4 = 259 / 263 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_five_one]
  norm_num

theorem suffix_fresh_five_two :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 2 4 = 129 / 263 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_five_two]
  norm_num

theorem suffix_fresh_five_three :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 3 4 = 64 / 263 := by
  rw [suffixUse_eq_stock_sub_prefix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prefix_fresh_five_three]
  norm_num

end SafeAgents.TwoRates.CrossThetaFreshSlice

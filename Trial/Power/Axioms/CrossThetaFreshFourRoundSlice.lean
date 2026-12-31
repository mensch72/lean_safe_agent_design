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


/-! ### Stock scaling on the fresh slice -/

theorem use_fresh_one_zero_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 0 =
      (64 / 4169) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 0 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_one_zero]
  ring

theorem use_fresh_one_one_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 =
      (3592 / 4169) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_one_one]
  ring

theorem use_fresh_one_two_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 =
      (449 / 4169) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_one_two]
  ring

theorem use_fresh_one_three_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 =
      (64 / 4169) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_one_three]
  ring

theorem prefix_fresh_one_one_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 =
      (64 / 4169) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_one_one]
  ring

theorem prefix_fresh_one_two_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 =
      (3656 / 4169) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_one_two]
  ring

theorem prefix_fresh_one_three_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 =
      (4105 / 4169) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_one_three]
  ring

theorem prefix_fresh_one_four_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 4 =
      (1) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_one_four]
  ring

theorem suffix_fresh_one_one_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 4 =
      (4105 / 4169) * R := by
  have h := suffixUse_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_one_one]
  ring

theorem suffix_fresh_one_two_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 4 =
      (513 / 4169) * R := by
  have h := suffixUse_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_one_two]
  ring

theorem suffix_fresh_one_three_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 4 =
      (64 / 4169) * R := by
  have h := suffixUse_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_one_three]
  ring

theorem use_fresh_two_zero_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 0 =
      (16 / 1045) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 0 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_two_zero]
  ring

theorem use_fresh_two_one_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 =
      (772 / 1045) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_two_one]
  ring

theorem use_fresh_two_two_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 =
      (193 / 1045) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_two_two]
  ring

theorem use_fresh_two_three_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 =
      (64 / 1045) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_two_three]
  ring

theorem prefix_fresh_two_one_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 =
      (16 / 1045) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_two_one]
  ring

theorem prefix_fresh_two_two_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 =
      (788 / 1045) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_two_two]
  ring

theorem prefix_fresh_two_three_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 =
      (981 / 1045) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_two_three]
  ring

theorem prefix_fresh_two_four_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 4 =
      (1) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_two_four]
  ring

theorem suffix_fresh_two_one_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 =
      (1029 / 1045) * R := by
  have h := suffixUse_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_two_one]
  ring

theorem suffix_fresh_two_two_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 4 =
      (257 / 1045) * R := by
  have h := suffixUse_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_two_two]
  ring

theorem suffix_fresh_two_three_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 4 =
      (64 / 1045) * R := by
  have h := suffixUse_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_two_three]
  ring

theorem use_fresh_five_zero_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 0 =
      (4 / 263) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 0 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_five_zero]
  ring

theorem use_fresh_five_one_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 =
      (130 / 263) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_five_one]
  ring

theorem use_fresh_five_two_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 =
      (65 / 263) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_five_two]
  ring

theorem use_fresh_five_three_mul (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 =
      (64 / 263) * R := by
  have h := roundUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, use_fresh_five_three]
  ring

theorem prefix_fresh_five_one_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 =
      (4 / 263) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_five_one]
  ring

theorem prefix_fresh_five_two_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 =
      (134 / 263) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_five_two]
  ring

theorem prefix_fresh_five_three_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 =
      (199 / 263) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_five_three]
  ring

theorem prefix_fresh_five_four_mul (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 4 =
      (1) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 4 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, prefix_fresh_five_four]
  ring

theorem suffix_fresh_five_one_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 4 =
      (259 / 263) * R := by
  have h := suffixUse_scale 4 1 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_five_one]
  ring

theorem suffix_fresh_five_two_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 4 =
      (129 / 263) * R := by
  have h := suffixUse_scale 4 2 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_five_two]
  ring

theorem suffix_fresh_five_three_mul (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
      (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 4 =
      (64 / 263) * R := by
  have h := suffixUse_scale 4 3 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1 R
  simp only [mul_one] at h
  rw [h, suffix_fresh_five_three]
  ring


/-! ### Stock-scaled exact gap identities across exponents -/

theorem datedGap_fresh_one_two_zero (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 0 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 0 =
        (16 / 396055) * R := by
  rw [use_fresh_one_zero_mul, use_fresh_two_zero_mul]
  ring

theorem datedGap_fresh_one_two_one (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 =
        (48652 / 396055) * R := by
  rw [use_fresh_one_one_mul, use_fresh_two_one_mul]
  ring

theorem datedGap_fresh_one_two_two (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 =
        ((-2772 : ℝ) / 36005) * R := by
  rw [use_fresh_one_two_mul, use_fresh_two_two_mul]
  ring

theorem datedGap_fresh_one_two_three (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 =
        ((-18176 : ℝ) / 396055) * R := by
  rw [use_fresh_one_three_mul, use_fresh_two_three_mul]
  ring

theorem datedGap_fresh_two_five_zero (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 0 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 0 =
        (28 / 274835) * R := by
  rw [use_fresh_two_zero_mul, use_fresh_five_zero_mul]
  ring

theorem datedGap_fresh_two_five_one (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 =
        (67186 / 274835) * R := by
  rw [use_fresh_two_one_mul, use_fresh_five_one_mul]
  ring

theorem datedGap_fresh_two_five_two (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 =
        ((-17166 : ℝ) / 274835) * R := by
  rw [use_fresh_two_two_mul, use_fresh_five_two_mul]
  ring

theorem datedGap_fresh_two_five_three (R : ℝ) :
    roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 -
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 =
        ((-50048 : ℝ) / 274835) * R := by
  rw [use_fresh_two_three_mul, use_fresh_five_three_mul]
  ring

theorem prefixGap_fresh_one_two_one (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 =
        (16 / 396055) * R := by
  rw [prefix_fresh_one_one_mul, prefix_fresh_two_one_mul]
  ring

theorem prefixGap_fresh_one_two_two (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 =
        (48668 / 396055) * R := by
  rw [prefix_fresh_one_two_mul, prefix_fresh_two_two_mul]
  ring

theorem prefixGap_fresh_one_two_three (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 =
        (18176 / 396055) * R := by
  rw [prefix_fresh_one_three_mul, prefix_fresh_two_three_mul]
  ring

theorem prefixGap_fresh_two_five_one (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 =
        (28 / 274835) * R := by
  rw [prefix_fresh_two_one_mul, prefix_fresh_five_one_mul]
  ring

theorem prefixGap_fresh_two_five_two (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 =
        (67214 / 274835) * R := by
  rw [prefix_fresh_two_two_mul, prefix_fresh_five_two_mul]
  ring

theorem prefixGap_fresh_two_five_three (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 -
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 =
        (50048 / 274835) * R := by
  rw [prefix_fresh_two_three_mul, prefix_fresh_five_three_mul]
  ring

theorem suffixGap_fresh_two_one_one (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 4 =
        (16 / 396055) * R := by
  rw [suffix_fresh_two_one_mul, suffix_fresh_one_one_mul]
  ring

theorem suffixGap_fresh_two_one_two (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 4 =
        (48668 / 396055) * R := by
  rw [suffix_fresh_two_two_mul, suffix_fresh_one_two_mul]
  ring

theorem suffixGap_fresh_two_one_three (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 4 =
        (18176 / 396055) * R := by
  rw [suffix_fresh_two_three_mul, suffix_fresh_one_three_mul]
  ring

theorem suffixGap_fresh_five_two_one (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 =
        (28 / 274835) * R := by
  rw [suffix_fresh_five_one_mul, suffix_fresh_two_one_mul]
  ring

theorem suffixGap_fresh_five_two_two (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 4 =
        (67214 / 274835) * R := by
  rw [suffix_fresh_five_two_mul, suffix_fresh_two_two_mul]
  ring

theorem suffixGap_fresh_five_two_three (R : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 4 -
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 4 =
        (50048 / 274835) * R := by
  rw [suffix_fresh_five_three_mul, suffix_fresh_two_three_mul]
  ring


/-! ### Strict cross-exponent chains at fixed positive stock -/

theorem crossTheta_prefix_chain_fresh (R : ℝ) (hR : 0 < R) :
    (roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1) ∧
    (roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2) ∧
    (roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3) := by
  have h1 := prefixGap_fresh_one_two_one R
  have h2 := prefixGap_fresh_two_five_one R
  have h3 := prefixGap_fresh_one_two_two R
  have h4 := prefixGap_fresh_two_five_two R
  have h5 := prefixGap_fresh_one_two_three R
  have h6 := prefixGap_fresh_two_five_three R
  constructor
  · constructor <;> nlinarith [hR, h1, h2]
  constructor
  · constructor <;> nlinarith [hR, h3, h4]
  · constructor <;> nlinarith [hR, h5, h6]

theorem crossTheta_suffix_chain_fresh (R : ℝ) (hR : 0 < R) :
    (suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 ∧
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 1 4) ∧
    (suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 4 ∧
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 2 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 2 4) ∧
    (suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 3 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 4 ∧
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 3 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 3 4) := by
  have h1 := suffixGap_fresh_two_one_one R
  have h2 := suffixGap_fresh_five_two_one R
  have h3 := suffixGap_fresh_two_one_two R
  have h4 := suffixGap_fresh_five_two_two R
  have h5 := suffixGap_fresh_two_one_three R
  have h6 := suffixGap_fresh_five_two_three R
  constructor
  · constructor <;> nlinarith [hR, h1, h2]
  constructor
  · constructor <;> nlinarith [hR, h3, h4]
  · constructor <;> nlinarith [hR, h5, h6]

/-- Over the whole horizon all three fresh-slice canonical plans use exactly
the same stock. -/
theorem crossTheta_prefix_full_eq_fresh (R : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 4 = R ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 4 = R ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 R) 4 = R := by
  rw [prefix_fresh_one_four_mul, prefix_fresh_two_four_mul, prefix_fresh_five_four_mul]
  exact ⟨by ring, by ring, by ring⟩


/-! ### Dated use: mixed order and failure of any global datewise order -/

theorem dated_use_fresh_chains :
    (roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 0 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 0 ∧
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 0 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 0) ∧
    (roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 1 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 ∧
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1) ∧
    (roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 2 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 2 ∧
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 2 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 2) ∧
    (roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 3 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 3 ∧
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 3 <
      roundUse (63 / 64 : ℝ) (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) 3) := by
  simp only [use_fresh_one_zero, use_fresh_one_one, use_fresh_one_two,
    use_fresh_one_three, use_fresh_two_zero, use_fresh_two_one, use_fresh_two_two,
    use_fresh_two_three, use_fresh_five_zero, use_fresh_five_one,
    use_fresh_five_two, use_fresh_five_three]
  constructor
  · constructor <;> norm_num
  constructor
  · constructor <;> norm_num
  constructor
  · constructor <;> norm_num
  · constructor <;> norm_num

theorem dated_use_fresh_no_global_order :
    (¬ ∀ t : ℕ, t < 4 →
      roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) t ≤
        roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) t) ∧
    (¬ ∀ t : ℕ, t < 4 →
      roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) t ≤
        roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 1) t) ∧
    (¬ ∀ t : ℕ, t < 4 →
      roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) t ≤
        roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) t) ∧
    (¬ ∀ t : ℕ, t < 4 →
      roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) t ≤
        roundUse (63 / 64 : ℝ)
          (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) t) := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [use_fresh_five_two, use_fresh_one_two] at h2
    norm_num at h2
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    rw [use_fresh_one_zero, use_fresh_five_zero] at h0
    norm_num at h0
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [use_fresh_two_two, use_fresh_one_two] at h2
    norm_num at h2
  · intro h
    have h0 := h 0 (by norm_num)
    rw [use_fresh_one_zero, use_fresh_two_zero] at h0
    norm_num at h0


/-! ### Sharp stock-and-exponent thresholds -/

theorem crossThetaStock_fresh_prefix_one_two_one_iff (R S : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 S) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 ↔
      379 * S < 380 * R := by
  rw [prefix_fresh_two_one_mul, prefix_fresh_one_one_mul]
  constructor <;> intro h <;> nlinarith

theorem crossThetaStock_fresh_prefix_one_five_one_iff (R S : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 S) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 ↔
      4169 * S < 4208 * R := by
  rw [prefix_fresh_five_one_mul, prefix_fresh_one_one_mul]
  constructor <;> intro h <;> nlinarith

theorem crossThetaStock_fresh_prefix_one_five_two_iff (R S : ℝ) :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 S) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 ↔
      1045 * S < 1052 * R := by
  rw [prefix_fresh_five_one_mul, prefix_fresh_two_one_mul]
  constructor <;> intro h <;> nlinarith

theorem crossThetaStock_fresh_suffix_one_two_one_iff (R S : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 S) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 1 4 ↔
      389991 * S < 389975 * R := by
  rw [suffix_fresh_two_one_mul, suffix_fresh_one_one_mul]
  constructor <;> intro h <;> nlinarith

theorem crossThetaStock_fresh_suffix_one_five_two_iff (R S : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 5 S) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 R) 1 4 ↔
      38665 * S < 38661 * R := by
  rw [suffix_fresh_five_one_mul, suffix_fresh_two_one_mul]
  constructor <;> intro h <;> nlinarith

theorem crossThetaStock_fresh_suffix_two_two_one_iff (R S : ℝ) :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 S) 2 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 R) 2 4 ↔
      97403 * S < 48735 * R := by
  rw [suffix_fresh_two_two_mul, suffix_fresh_one_two_mul]
  constructor <;> intro h <;> nlinarith

/-- The first-prefix threshold between exponents two and one is sharp:
equality holds at its rational boundary stock `380/379`, and doubling the
stock reverses the strict order. -/
theorem crossThetaStock_fresh_prefix_one_boundary_and_reversal :
    roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 (380 / 379)) 1 =
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 ∧
    (roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 ∧
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 <
      roundPrefixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 2) 1) := by
  simp only [prefix_fresh_two_one_mul, prefix_fresh_one_one_mul]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- The first-suffix threshold between exponents two and one is sharp:
equality holds at the rational boundary `389975/389991`, and the strict order
reverses between stocks `1/2` and `1`. -/
theorem crossThetaStock_fresh_suffix_one_boundary_and_reversal :
    suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 (389975 / 389991)) 1 4 =
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 4 ∧
    (suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 (1 / 2)) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 4 ∧
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 1 1) 1 4 <
      suffixUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) 2 1) 1 4) := by
  simp only [suffix_fresh_two_one_mul, suffix_fresh_one_one_mul]
  constructor
  · norm_num
  · constructor <;> norm_num


/-! ### General structural and general-exponent laws for the slice -/

/-- A general cross-discount law valid on every finite horizon and at every
positive stock: the suffix-use gap between two exponents is minus the
prefix-use gap. -/
theorem suffixUse_gap_eq_prefixUse_gap
    {K n : ℕ} {a g θ θ' R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hθ' : 0 < θ') (hR : 0 < R) (hn : 1 ≤ n) (hnK : n ≤ K) :
    suffixUse a (roundOptimalPlan K a g θ' R) n K -
        suffixUse a (roundOptimalPlan K a g θ R) n K =
      roundPrefixUse a (roundOptimalPlan K a g θ R) n -
        roundPrefixUse a (roundOptimalPlan K a g θ' R) n := by
  rw [suffixUse_eq_stock_sub_prefix (K := K) (n := n) (a := a) (g := g)
        (θ := θ') (R := R) ha0 ha1 hg0 hg1 hθ' hR hn hnK,
    suffixUse_eq_stock_sub_prefix (K := K) (n := n) (a := a) (g := g)
        (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hn hnK]
  ring

/-- On the whole family `a = 63/64`, `g = 1/64` the first two counts have
ratio one at every exponent. -/
theorem c0_fresh_general (θ : ℝ) :
    roundC0 (63 / 64 : ℝ) (1 / 64 : ℝ) θ = 1 := by
  unfold roundC0
  rw [show (1 / 64 : ℝ) / (1 - 63 / 64) = 1 by norm_num, Real.one_rpow]

/-- The no-ban threshold is strict on the whole slice for every exponent
`θ > -1`. -/
theorem threshold_fresh_general {θ : ℝ} (hθ : -1 < θ) :
    (63 / 64 : ℝ) + (1 / 64 : ℝ) * (63 / 64 : ℝ) ^ (θ + 1) < 1 := by
  have hpow := Real.rpow_lt_one (x := (63 / 64 : ℝ)) (z := θ + 1)
    (by norm_num) (by norm_num) (by linarith)
  nlinarith

theorem D_fresh_general (θ : ℝ) :
    roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ =
      1 + (1 / 64 : ℝ) * geomSum (roundK (1 / 64 : ℝ) θ) 3 := by
  unfold roundD
  rw [show (4 : ℕ) - 1 = 3 by norm_num, c0_fresh_general]
  ring

theorem ban_fresh_general {θ : ℝ} (hθ : -1 < θ) :
    roundOptimalBan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt (threshold_fresh_general hθ)

theorem plan_fresh_general {θ : ℝ} (hθ : -1 < θ) :
    roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ 1 =
      roundCandV 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ 1 := by
  unfold roundOptimalPlan
  rw [ban_fresh_general hθ]
  exact roundBanCandV_zero 4 _ _ _ _ (by norm_num)

theorem plan_fresh_general_mul {θ : ℝ} (hθ : -1 < θ) (R : ℝ) :
    roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ R =
      roundCandV 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ R := by
  unfold roundOptimalPlan
  rw [ban_fresh_general hθ]
  exact roundBanCandV_zero 4 _ _ _ _ (by norm_num)

/-- General-exponent first dated use on the slice is exactly
`(R / roundD) * (1/64)`. -/
theorem use_fresh_general_zero {θ : ℝ} (hθ : -1 < θ) (R : ℝ) :
    roundUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ R) 0 =
      (R / roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ) * (1 / 64) := by
  rw [plan_fresh_general_mul hθ R]
  unfold roundUse
  rw [roundCandV_zero_date (K := 4) (63 / 64 : ℝ) (1 / 64 : ℝ) θ R (by norm_num),
    roundCandV_of_pos (K := 4) (63 / 64 : ℝ) (1 / 64 : ℝ) θ R
      (by norm_num) (by norm_num)]
  rw [c0_fresh_general]
  ring

/-- General-exponent terminal dated use on the slice is exactly
`(R / roundD) * k^2`. -/
theorem use_fresh_general_three {θ : ℝ} (hθ : -1 < θ) (R : ℝ) :
    roundUse (63 / 64 : ℝ)
        (roundOptimalPlan 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ R) 3 =
      (R / roundD 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ) *
        roundK (1 / 64 : ℝ) θ ^ 2 := by
  rw [plan_fresh_general_mul hθ R]
  unfold roundUse
  rw [roundCandV_eq_zero 4 (63 / 64 : ℝ) (1 / 64 : ℝ) θ R,
    roundCandV_of_pos (K := 4) (63 / 64 : ℝ) (1 / 64 : ℝ) θ R
      (by norm_num) (by norm_num)]
  rw [c0_fresh_general]
  norm_num

end SafeAgents.TwoRates.CrossThetaFreshSlice

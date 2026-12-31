import Trial.Power.Axioms.PlanCumulativeUse
import Trial.Power.Axioms.WorkedSharpTruncation

/-!
# Cumulative stock use across two discount parameters

The merged cumulative-use laws compare horizons and stocks at fixed discount
parameters. This file gives exact cross-discount evaluations on a rational
three-round slice. Both discounts are in the no-ban regime, but their active
tails have different geometric ratios, and every proper nonempty prefix uses
strictly less stock at the larger discount.
-/

namespace SafeAgents.TwoRates.CumulativeDiscountExample

/-- The geometric ratio at the larger discount. -/
theorem roundK_one_quarter : roundK (1 / 4 : ℝ) 1 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1 <;> norm_num

/-- The first tail ratio at the larger discount. -/
theorem roundBanRho_zero_one_quarter :
    roundBanRho (3 / 4 : ℝ) (1 / 4 : ℝ) 1 0 = 1 := by
  unfold roundBanRho
  norm_num [roundPeakH]

/-- The larger-discount slice is also in the strict no-ban regime. -/
theorem roundFirstBanCrossing_one_quarter :
    roundFirstBanCrossing (3 / 4 : ℝ) (1 / 4 : ℝ) 1 = 0 := by
  apply roundFirstBanCrossing_eq_zero_of_neg_at_zero
  norm_num [roundBanD, roundBanB, geomSum, Real.rpow_natCast]

/-- Both canonical three-round plans have zero optimal ban. -/
theorem roundOptimalBan_low :
    roundOptimalBan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
  unfold roundOptimalBan
  rw [worked_roundFirstBanCrossing]
  norm_num

theorem roundOptimalBan_high :
    roundOptimalBan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 = 0 := by
  unfold roundOptimalBan
  rw [roundFirstBanCrossing_one_quarter]
  norm_num

/-- The two three-round stock normalisations. -/
theorem roundPeakD_low_three :
    roundPeakD 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 0 = 37 / 32 := by
  have h := worked_roundPeakD 2
  norm_num at h ⊢
  exact h

theorem roundPeakD_high_three :
    roundPeakD 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 0 = 11 / 8 := by
  unfold roundPeakD
  rw [show 3 - 0 - 1 = 2 by omega, roundBanRho_zero_one_quarter,
    roundK_one_quarter]
  norm_num [geomSum, Finset.sum_range_succ]

/-- Exact cumulative use at the smaller discount. -/
theorem roundPrefixUse_low_one :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 1 = 20 / 37 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_low, roundBanCandV, roundPeakD_low_three,
    worked_roundBanRho_zero, worked_roundK]

theorem roundPrefixUse_low_two :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 2 = 33 / 37 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_low, roundBanCandV, roundPeakD_low_three,
    worked_roundBanRho_zero, worked_roundK]

theorem roundPrefixUse_low_three :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 3 = 1 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_low, roundBanCandV, roundPeakD_low_three,
    worked_roundBanRho_zero, worked_roundK]

/-- Exact cumulative use at the larger discount. -/
theorem roundPrefixUse_high_one :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 1 = 2 / 11 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_high, roundBanCandV, roundPeakD_high_three,
    roundBanRho_zero_one_quarter, roundK_one_quarter]

theorem roundPrefixUse_high_two :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 2 = 7 / 11 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_high, roundBanCandV, roundPeakD_high_three,
    roundBanRho_zero_one_quarter, roundK_one_quarter]

theorem roundPrefixUse_high_three :
    roundPrefixUse (3 / 4 : ℝ)
      (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 3 = 1 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_high, roundBanCandV, roundPeakD_high_three,
    roundBanRho_zero_one_quarter, roundK_one_quarter]

/-- Increasing the discount strictly decreases every proper nonempty prefix
use in this slice, while both plans consume the whole stock over all three
rounds. -/
theorem roundPrefixUse_discount_lt_example :
    roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 1 <
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 1 ∧
    roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 2 <
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 2 ∧
    roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 4 : ℝ) 1 1) 3 =
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 3 := by
  rw [roundPrefixUse_high_one, roundPrefixUse_low_one,
    roundPrefixUse_high_two, roundPrefixUse_low_two,
    roundPrefixUse_high_three, roundPrefixUse_low_three]
  norm_num

end SafeAgents.TwoRates.CumulativeDiscountExample

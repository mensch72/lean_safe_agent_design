import Trial.Power.Axioms.PlanCumulativeDiscountStatics
import Trial.Power.Axioms.WorkedSharpTruncationEightNinths

/-!
# Cumulative stock use across two gain parameters

The merged cumulative-use laws compare horizons and stocks, and the rational
cross-parameter example varies the discount. This file gives the analogous
exact cross-gain evaluations on a three-round slice. Both gains are in the
no-ban regime; every proper nonempty prefix uses strictly less stock at the
larger gain, while both plans consume the whole stock over all three rounds.
-/

namespace SafeAgents.TwoRates.CumulativeGainExample

/-- The canonical three-round plan at the larger gain has zero optimal ban. -/
theorem roundOptimalBan_highGain :
    roundOptimalBan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 = 0 := by
  unfold roundOptimalBan
  rw [WorkedEightNinths.eightNinths_roundFirstBanCrossing]
  norm_num

/-- The three-round stock normalisation at the larger gain. -/
theorem roundPeakD_highGain_three :
    roundPeakD 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 0 = 53 / 48 := by
  have h := WorkedEightNinths.eightNinths_roundPeakD 2
  norm_num at h ⊢
  exact h

/-- Exact cumulative use at the larger gain. -/
theorem roundPrefixUse_highGain_one :
    roundPrefixUse (8 / 9 : ℝ)
      (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 1 = 16 / 53 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_highGain, roundBanCandV, roundPeakD_highGain_three,
    WorkedEightNinths.eightNinths_roundBanRho_zero,
    WorkedEightNinths.eightNinths_roundK]

theorem roundPrefixUse_highGain_two :
    roundPrefixUse (8 / 9 : ℝ)
      (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 2 = 44 / 53 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_highGain, roundBanCandV, roundPeakD_highGain_three,
    WorkedEightNinths.eightNinths_roundBanRho_zero,
    WorkedEightNinths.eightNinths_roundK]

theorem roundPrefixUse_highGain_three :
    roundPrefixUse (8 / 9 : ℝ)
      (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 3 = 1 := by
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundOptimalPlan,
    roundOptimalBan_highGain, roundBanCandV, roundPeakD_highGain_three,
    WorkedEightNinths.eightNinths_roundBanRho_zero,
    WorkedEightNinths.eightNinths_roundK]

/-- Increasing the gain strictly decreases every proper nonempty prefix use
in this slice, while both plans consume the whole stock over all three rounds. -/
theorem roundPrefixUse_gain_lt_example :
    roundPrefixUse (8 / 9 : ℝ)
        (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 1 <
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 1 ∧
    roundPrefixUse (8 / 9 : ℝ)
        (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 2 <
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 2 ∧
    roundPrefixUse (8 / 9 : ℝ)
        (roundOptimalPlan 3 (8 / 9 : ℝ) (1 / 16 : ℝ) 1 1) 3 =
      roundPrefixUse (3 / 4 : ℝ)
        (roundOptimalPlan 3 (3 / 4 : ℝ) (1 / 16 : ℝ) 1 1) 3 := by
  rw [roundPrefixUse_highGain_one,
    CumulativeDiscountExample.roundPrefixUse_low_one,
    roundPrefixUse_highGain_two,
    CumulativeDiscountExample.roundPrefixUse_low_two,
    roundPrefixUse_highGain_three,
    CumulativeDiscountExample.roundPrefixUse_low_three]
  norm_num

end SafeAgents.TwoRates.CumulativeGainExample

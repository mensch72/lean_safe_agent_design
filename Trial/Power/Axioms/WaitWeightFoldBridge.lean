import Trial.Power.OwnReference.StockOwnFoldThresholdRates
import Trial.Power.Axioms.WaitWeightSumConvolution

/-!
# Wait-weight coordinates for the stock losses and fold thresholds

The wait weights at horizons one and two, with rates `1` and `γr`, are
`1 + γr` and `1 + γr + γr²`.  They provide exact coordinates for both pure
three-date stock losses, and hence for the loss ratio driving the two fold
thresholds.  We prove these general bridge identities and evaluate them at the
fresh rational tuple `(γh, ζ, γr, η) = (3, 1, 8/23, 1)`, where both losses are
rational squares.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

open Finset SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

/-! ## The first two wait weights at unit first rate -/

theorem waitWeight_unit_left_one (g : ℝ) :
    waitWeight 1 g 1 = 1 + g := by
  norm_num [waitWeight, Finset.sum_range_succ]

theorem waitWeight_unit_left_two (g : ℝ) :
    waitWeight 1 g 2 = 1 + g + g ^ 2 := by
  norm_num [waitWeight, Finset.sum_range_succ]

/-! ## Exact wait-weight coordinates of the pure stock losses -/

/-- The full pure-hold loss in the horizon-one and horizon-two wait-weight coordinates. -/
theorem stockHoldLoss_eq_waitWeight_coordinates (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η =
      (stockStartCount γh ζ ^ (-(η / ζ))) * waitWeight 1 γr 1 +
        (2 : ℝ) ^ (-(η / ζ)) *
          (waitWeight 1 γr 2 - waitWeight 1 γr 1) := by
  rw [waitWeight_unit_left_one, waitWeight_unit_left_two]
  simp only [stockHoldLoss, stockHoldTailLoss]
  ring

/-- The full pure-use loss in the second unit-rate wait-weight coordinate. -/
theorem stockUseLoss_eq_waitWeight_coordinates (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η =
      (stockStartCount γh ζ ^ (-(η / ζ))) + waitWeight 1 γr 2 - 1 := by
  rw [waitWeight_unit_left_two]
  simp only [stockUseLoss, stockUseTailLoss]
  ring

/-- The mixed own-reference loss inherits the same wait-weight coordinates. -/
theorem stockOwnLoss_eq_waitWeight_coordinates (γh ζ γr η x : ℝ) :
    stockOwnLoss γh ζ γr η x =
      x * ((stockStartCount γh ζ ^ (-(η / ζ))) * waitWeight 1 γr 1 +
        (2 : ℝ) ^ (-(η / ζ)) *
          (waitWeight 1 γr 2 - waitWeight 1 γr 1)) +
        (1 - x) * ((stockStartCount γh ζ ^ (-(η / ζ))) +
          waitWeight 1 γr 2 - 1) := by
  unfold stockOwnLoss
  rw [stockHoldLoss_eq_waitWeight_coordinates,
    stockUseLoss_eq_waitWeight_coordinates]

/-- The loss ratio driving the fold thresholds, expressed entirely through the
stock count factors and the horizon-one and horizon-two wait weights. -/
theorem stockOwnLossRatio_eq_waitWeight_coordinates (γh ζ γr η : ℝ) :
    stockOwnLossRatio γh ζ γr η =
      ((stockStartCount γh ζ ^ (-(η / ζ))) * waitWeight 1 γr 1 +
        (2 : ℝ) ^ (-(η / ζ)) *
          (waitWeight 1 γr 2 - waitWeight 1 γr 1)) /
        ((stockStartCount γh ζ ^ (-(η / ζ))) + waitWeight 1 γr 2 - 1) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_eq_waitWeight_coordinates,
    stockUseLoss_eq_waitWeight_coordinates]

/-! ## The rational tuple `(3, 1, 8/23, 1)` -/

theorem waitWeight_eight_twentythirds_one :
    waitWeight 1 (8 / 23 : ℝ) 1 = 31 / 23 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_eight_twentythirds_two :
    waitWeight 1 (8 / 23 : ℝ) 2 = 777 / 529 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

/-- The wait-weight bridge evaluates the pure-hold loss to `(29/46)²`. -/
theorem stockHoldLoss_three_one_eight_twentythirds_one :
    stockHoldLoss 3 1 (8 / 23 : ℝ) 1 = 841 / 2116 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

/-- The wait-weight bridge evaluates the pure-use loss to `(39/46)²`. -/
theorem stockUseLoss_three_one_eight_twentythirds_one :
    stockUseLoss 3 1 (8 / 23 : ℝ) 1 = 1521 / 2116 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two, pow_two]

theorem stockOwnLossRatio_three_one_eight_twentythirds_one :
    stockOwnLossRatio 3 1 (8 / 23 : ℝ) 1 = 841 / 1521 := by
  rw [stockOwnLossRatio_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem sqrt_stockHoldLoss_three_one_eight_twentythirds_one :
    Real.sqrt (stockHoldLoss 3 1 (8 / 23 : ℝ) 1) = 29 / 46 := by
  rw [stockHoldLoss_three_one_eight_twentythirds_one]
  rw [show (841 / 2116 : ℝ) = (29 / 46) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_eight_twentythirds_one :
    Real.sqrt (stockUseLoss 3 1 (8 / 23 : ℝ) 1) = 39 / 46 := by
  rw [stockUseLoss_three_one_eight_twentythirds_one]
  rw [show (1521 / 2116 : ℝ) = (39 / 46) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The upper fold threshold at the rational wait-weight tuple. -/
theorem stockOwnFoldStrengthThreshold_three_one_eight_twentythirds_one :
    stockOwnFoldStrengthThreshold 3 1 (8 / 23 : ℝ) 1 =
      (34 / 5) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_eight_twentythirds_one,
    sqrt_stockHoldLoss_three_one_eight_twentythirds_one]
  ring

/-- The lower fold threshold at the rational wait-weight tuple. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_eight_twentythirds_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (8 / 23 : ℝ) 1 =
      (5 / 34) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_eight_twentythirds_one,
    sqrt_stockHoldLoss_three_one_eight_twentythirds_one]
  ring

/-- The exact fold-threshold gap at the rational wait-weight tuple. -/
theorem stockOwnFoldThresholdGap_three_one_eight_twentythirds_one :
    stockOwnFoldThresholdGap 3 1 (8 / 23 : ℝ) 1 =
      (1131 / 170) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_eight_twentythirds_one,
    stockOwnFoldLowerStrengthThreshold_three_one_eight_twentythirds_one]
  ring

end SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

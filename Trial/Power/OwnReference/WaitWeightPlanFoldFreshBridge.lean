import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / round-loss / fold-threshold bridge

At `(γh, ζ, γr, η) = (3, 1, 15/34, 1)`, the first two unit-rate wait
weights evaluate the two pure stock losses as the rational squares
`(23/34)²` and `(16/17)²`.  The same values are the terminal-inclusive
losses of the two pure three-date round profiles.  Consequently the mixed
own-reference loss, the loss ratio, both zero-discriminant strengths and
their gap all have explicit closed forms.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FreshWaitWeightPlanFoldBridge

open Finset SafeAgents SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates at `γr = 15/34` -/

theorem waitWeight_fifteen_thirtyfourths_one :
    waitWeight 1 (15 / 34 : ℝ) 1 = 49 / 34 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_fifteen_thirtyfourths_two :
    waitWeight 1 (15 / 34 : ℝ) 2 = 1891 / 1156 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

/-! ## The pure stock losses and their terminal-inclusive round forms -/

theorem stockHoldLoss_three_one_fifteen_thirtyfourths_one :
    stockHoldLoss 3 1 (15 / 34 : ℝ) 1 = 529 / 1156 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_fifteen_thirtyfourths_one :
    stockUseLoss 3 1 (15 / 34 : ℝ) 1 = 256 / 289 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

/-- The pure hold stock loss is exactly the terminal-inclusive loss of its
three-date two-rates profile at the fresh rational tuple. -/
theorem roundLossThrough_hold_three_one_fifteen_thirtyfourths_one :
    roundLossThrough (15 / 34 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      529 / 1156 := by
  have h : roundLossThrough (15 / 34 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 529 / 1156 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_fifteen_thirtyfourths_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is exactly the terminal-inclusive loss of its
three-date two-rates profile at the fresh rational tuple. -/
theorem roundLossThrough_use_three_one_fifteen_thirtyfourths_one :
    roundLossThrough (15 / 34 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      256 / 289 := by
  have h : roundLossThrough (15 / 34 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 256 / 289 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_fifteen_thirtyfourths_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the corresponding convex combination of
the two explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_fifteen_thirtyfourths_one (x : ℝ) :
    stockOwnLoss 3 1 (15 / 34 : ℝ) 1 x =
      x * roundLossThrough (15 / 34 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (15 / 34 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_fifteen_thirtyfourths_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (15 / 34 : ℝ) 1 x =
      x * (529 / 1156 : ℝ) + (1 - x) * (256 / 289 : ℝ) := by
  rw [stockOwnLoss_three_one_fifteen_thirtyfourths_one,
    roundLossThrough_hold_three_one_fifteen_thirtyfourths_one,
    roundLossThrough_use_three_one_fifteen_thirtyfourths_one]

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_fifteen_thirtyfourths_one :
    stockOwnLossRatio 3 1 (15 / 34 : ℝ) 1 = 529 / 1024 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_fifteen_thirtyfourths_one,
    stockUseLoss_three_one_fifteen_thirtyfourths_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_fifteen_thirtyfourths_one :
    Real.sqrt (stockHoldLoss 3 1 (15 / 34 : ℝ) 1) = 23 / 34 := by
  rw [stockHoldLoss_three_one_fifteen_thirtyfourths_one]
  rw [show (529 / 1156 : ℝ) = (23 / 34) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_fifteen_thirtyfourths_one :
    Real.sqrt (stockUseLoss 3 1 (15 / 34 : ℝ) 1) = 16 / 17 := by
  rw [stockUseLoss_three_one_fifteen_thirtyfourths_one]
  rw [show (256 / 289 : ℝ) = (16 / 17) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_fifteen_thirtyfourths_one :
    stockOwnFoldStrengthThreshold 3 1 (15 / 34 : ℝ) 1 =
      (55 / 9) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fifteen_thirtyfourths_one,
    sqrt_stockHoldLoss_three_one_fifteen_thirtyfourths_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_fifteen_thirtyfourths_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (15 / 34 : ℝ) 1 =
      (9 / 55) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fifteen_thirtyfourths_one,
    sqrt_stockHoldLoss_three_one_fifteen_thirtyfourths_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_fifteen_thirtyfourths_one :
    stockOwnFoldThresholdGap 3 1 (15 / 34 : ℝ) 1 =
      (2944 / 495) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_fifteen_thirtyfourths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_fifteen_thirtyfourths_one]
  ring

/-- The two explicit strengths straddle `log 2`, so this fresh tuple has a
strictly separated fold-threshold pair. -/
theorem stockOwnFoldThresholds_three_one_fifteen_thirtyfourths_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (15 / 34 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (15 / 34 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_fifteen_thirtyfourths_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_fifteen_thirtyfourths_one]
    nlinarith

theorem five_log_two_lt_stockOwnFoldThresholdGap_three_one_fifteen_thirtyfourths_one :
    5 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (15 / 34 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_fifteen_thirtyfourths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end SafeAgents.StockChain.OwnFixedPoint.FreshWaitWeightPlanFoldBridge

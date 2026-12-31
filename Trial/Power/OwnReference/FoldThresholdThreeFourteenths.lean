import Trial.Power.OwnReference.FoldThresholdGapBounds

/-!
# Exact fold-threshold separation on a rational parameter region

On the rational slice `γh = 3`, `ζ = η = 1`, the region `0 < γr ≤ 1 / 4`
has a uniform quantitative separation of the two fold thresholds.  At the
interior point `γr = 3 / 14`, both pure losses are rational squares, so the
thresholds and their gap also have exact closed forms.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdThreeFourteenths

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

/-- The pure hold loss at the rational instance. -/
theorem stockHoldLoss_three_one_three_fourteenths_one :
    stockHoldLoss 3 1 (3 / 14) 1 = 16 / 49 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The pure use loss at the rational instance. -/
theorem stockUseLoss_three_one_three_fourteenths_one :
    stockUseLoss 3 1 (3 / 14) 1 = 25 / 49 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The square root of the pure hold loss is rational at this instance. -/
theorem sqrt_stockHoldLoss_three_one_three_fourteenths_one :
    Real.sqrt (stockHoldLoss 3 1 (3 / 14) 1) = 4 / 7 := by
  rw [stockHoldLoss_three_one_three_fourteenths_one]
  rw [show (16 / 49 : ℝ) = (4 / 7) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The square root of the pure use loss is rational at this instance. -/
theorem sqrt_stockUseLoss_three_one_three_fourteenths_one :
    Real.sqrt (stockUseLoss 3 1 (3 / 14) 1) = 5 / 7 := by
  rw [stockUseLoss_three_one_three_fourteenths_one]
  rw [show (25 / 49 : ℝ) = (5 / 7) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The upper zero-discriminant strength is exactly `9 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_three_fourteenths_one :
    stockOwnFoldStrengthThreshold 3 1 (3 / 14) 1 = 9 * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_three_fourteenths_one,
    sqrt_stockHoldLoss_three_one_three_fourteenths_one]
  ring

/-- The lower zero-discriminant strength is exactly `log 2 / 9`. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (3 / 14) 1 =
      (1 / 9) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_three_fourteenths_one,
    sqrt_stockHoldLoss_three_one_three_fourteenths_one]
  ring

/-- The two explicit thresholds lie strictly on opposite sides of `log 2`. -/
theorem stockOwnFoldThresholds_three_one_three_fourteenths_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (3 / 14) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (3 / 14) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_three_fourteenths_one]
    nlinarith

/-- The lower and upper zero-discriminant strengths are strictly ordered. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one_lt_upper :
    stockOwnFoldLowerStrengthThreshold 3 1 (3 / 14) 1 <
      stockOwnFoldStrengthThreshold 3 1 (3 / 14) 1 :=
  stockOwnFoldThresholds_three_one_three_fourteenths_one_separated.1.trans
    stockOwnFoldThresholds_three_one_three_fourteenths_one_separated.2

/-- The threshold gap is exactly `80 / 9 * log 2`. -/
theorem stockOwnFoldThresholdGap_three_one_three_fourteenths_one :
    stockOwnFoldThresholdGap 3 1 (3 / 14) 1 = (80 / 9) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_three_fourteenths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_three_fourteenths_one]
  ring

/-- This instance has a quantitative threshold separation greater than
`8 * log 2`, rather than only the bare strict ordering. -/
theorem eight_log_two_lt_stockOwnFoldThresholdGap_three_one_three_fourteenths_one :
    8 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (3 / 14) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_three_fourteenths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- At this rational instance the fold discriminant factors with its two
explicitly separated zero strengths. -/
theorem stockOwnFoldDiscriminant_three_one_three_fourteenths_one_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (3 / 14) 1 β =
      (81 / 2401) * (β - 9 * Real.log 2) *
        (β - (1 / 9) * Real.log 2) := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_three_fourteenths_one,
    stockHoldLoss_three_one_three_fourteenths_one]
  ring

/-- The discriminant vanishes at the explicit upper strength. -/
theorem stockOwnFoldDiscriminant_three_one_three_fourteenths_one_upper :
    stockOwnFoldDiscriminant 3 1 (3 / 14) 1 (9 * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_three_fourteenths_one_factor]
  ring

/-- The discriminant vanishes at the explicit lower strength. -/
theorem stockOwnFoldDiscriminant_three_one_three_fourteenths_one_lower :
    stockOwnFoldDiscriminant 3 1 (3 / 14) 1 ((1 / 9) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_three_fourteenths_one_factor]
  ring

/-- At the intermediate strength `log 2`, the discriminant has an exact
negative rational coefficient. -/
theorem stockOwnFoldDiscriminant_three_one_three_fourteenths_one_log_two :
    stockOwnFoldDiscriminant 3 1 (3 / 14) 1 (Real.log 2) =
      -(576 / 2401) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_three_fourteenths_one_factor]
  ring

/-- The discriminant is strictly negative strictly between the two explicit
thresholds at the intermediate strength `log 2`. -/
theorem stockOwnFoldDiscriminant_three_one_three_fourteenths_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (3 / 14) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_three_fourteenths_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (576 / 2401 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  nlinarith

/-- On the whole rational region `0 < r ≤ 1 / 4` of the slice
`γh = 3`, `ζ = η = 1`, the lower threshold is at most `log 2 / 8` and
the upper threshold is at least `8 * log 2`. -/
theorem stockOwnFoldThresholds_three_one_quarter_region_separated
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    stockOwnFoldLowerStrengthThreshold 3 1 r 1 ≤ (1 / 8) * Real.log 2 ∧
      8 * Real.log 2 ≤ stockOwnFoldStrengthThreshold 3 1 r 1 := by
  have hH : stockHoldLoss 3 1 r 1 = (2 * r ^ 2 + r + 1) / 4 := by
    norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]
    ring
  have hU : stockUseLoss 3 1 r 1 = (2 * r + 1) ^ 2 / 4 := by
    norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
    ring
  have hHpos : 0 < stockHoldLoss 3 1 r 1 :=
    stockHoldLoss_pos (by norm_num) hr0.le
  have hUpos : 0 < stockUseLoss 3 1 r 1 :=
    stockUseLoss_pos (by norm_num) hr0.le
  have hq : (11 / 18 : ℝ) ≤ stockOwnLossRatio 3 1 r 1 := by
    rw [stockOwnLossRatio, hH, hU]
    have hden : 0 < (2 * r + 1) ^ 2 / 4 := by positivity
    rw [le_div_iff₀ hden]
    have hfactor : 0 ≤ (1 - 4 * r) * (2 * r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hfactor]
  have hq0 : 0 ≤ stockOwnLossRatio 3 1 r 1 := by
    rw [stockOwnLossRatio]
    exact div_nonneg hHpos.le hUpos.le
  have hq1 : stockOwnLossRatio 3 1 r 1 < 1 := by
    rw [stockOwnLossRatio, div_lt_one hUpos]
    exact stockHoldLoss_lt_stockUseLoss (by norm_num) (by norm_num) hr0
  have hs7 : (7 / 9 : ℝ) ≤ Real.sqrt (stockOwnLossRatio 3 1 r 1) := by
    apply (Real.le_sqrt' (by norm_num)).2
    nlinarith [hq]
  have hs1 : Real.sqrt (stockOwnLossRatio 3 1 r 1) < 1 := by
    have h := Real.sqrt_lt_sqrt hq0 hq1
    simpa using h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkey :
      8 * Real.log 2 * (1 - Real.sqrt (stockOwnLossRatio 3 1 r 1)) ≤
        Real.log 2 * (1 + Real.sqrt (stockOwnLossRatio 3 1 r 1)) := by
    have hs : 7 ≤ 9 * Real.sqrt (stockOwnLossRatio 3 1 r 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hs hlog.le
    nlinarith [hmul]
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hHpos.le hUpos]
    have hden : 0 < 1 + Real.sqrt (stockOwnLossRatio 3 1 r 1) := by
      have hnonneg := Real.sqrt_nonneg (stockOwnLossRatio 3 1 r 1)
      linarith
    apply (div_le_iff₀ hden).2
    nlinarith [hkey]
  · rw [stockOwnFoldStrengthThreshold_eq_lossRatio hHpos.le hUpos]
    have hden : 0 < 1 - Real.sqrt (stockOwnLossRatio 3 1 r 1) :=
      sub_pos.mpr hs1
    apply (le_div_iff₀ hden).2
    nlinarith [hkey]

/-- The uniform threshold gap on `0 < r ≤ 1 / 4` is at least
`63 / 8 * log 2`. -/
theorem stockOwnFoldThresholdGap_three_one_quarter_region_lower_bound
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    (63 / 8) * Real.log 2 ≤ stockOwnFoldThresholdGap 3 1 r 1 := by
  have h := stockOwnFoldThresholds_three_one_quarter_region_separated hr0 hr
  unfold stockOwnFoldThresholdGap
  linarith [h.1, h.2]

/-- In particular, the two thresholds are strictly separated throughout the
rational region, with `log 2` lying strictly between them. -/
theorem stockOwnFoldThresholds_three_one_quarter_region_strict
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    stockOwnFoldLowerStrengthThreshold 3 1 r 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 r 1 := by
  have h := stockOwnFoldThresholds_three_one_quarter_region_separated hr0 hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> linarith [h.1, h.2]

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdThreeFourteenths

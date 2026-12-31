import Trial.Power.OwnReference.FoldNormalForm

/-!
# A rational own-reference fold-threshold instance

In the slice `γh = 3`, `ζ = η = 1`, the discount `γr = 9 / 14` makes both
pure losses rational squares.  Consequently both zero-discriminant strengths
and the two double-root quadratic factorizations have exact closed forms.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldExplicitInstances

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

/-- The pure hold loss at the rational instance. -/
theorem stockHoldLoss_three_one_nine_fourteenths_one :
    stockHoldLoss 3 1 (9 / 14) 1 = 121 / 196 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The pure use loss at the rational instance. -/
theorem stockUseLoss_three_one_nine_fourteenths_one :
    stockUseLoss 3 1 (9 / 14) 1 = 64 / 49 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The square root of the pure hold loss is rational at this instance. -/
theorem sqrt_stockHoldLoss_three_one_nine_fourteenths_one :
    Real.sqrt (stockHoldLoss 3 1 (9 / 14) 1) = 11 / 14 := by
  rw [stockHoldLoss_three_one_nine_fourteenths_one]
  rw [show (121 / 196 : ℝ) = (11 / 14) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The square root of the pure use loss is rational at this instance. -/
theorem sqrt_stockUseLoss_three_one_nine_fourteenths_one :
    Real.sqrt (stockUseLoss 3 1 (9 / 14) 1) = 8 / 7 := by
  rw [stockUseLoss_three_one_nine_fourteenths_one]
  rw [show (64 / 49 : ℝ) = (8 / 7) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The upper zero-discriminant strength is exactly `27 / 5 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_nine_fourteenths_one :
    stockOwnFoldStrengthThreshold 3 1 (9 / 14) 1 = (27 / 5) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_nine_fourteenths_one,
    sqrt_stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- The lower zero-discriminant strength is exactly `5 / 27 * log 2`. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_nine_fourteenths_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (9 / 14) 1 = (5 / 27) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_nine_fourteenths_one,
    sqrt_stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- At the upper threshold the fold quadratic is an explicit rational square. -/
theorem stockOwnFoldQuad_three_one_nine_fourteenths_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (9 / 14) 1 ((27 / 5) * Real.log 2) x =
      (Real.log 2 / 196) * (27 * x - 16) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_nine_fourteenths_one,
    stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- At the lower threshold the fold quadratic is also an explicit rational square. -/
theorem stockOwnFoldQuad_three_one_nine_fourteenths_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (9 / 14) 1 ((5 / 27) * Real.log 2) x =
      (Real.log 2 / 196) * (5 * x - 16) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_nine_fourteenths_one,
    stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- The discriminant vanishes at the explicit upper strength. -/
theorem stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_upper :
    stockOwnFoldDiscriminant 3 1 (9 / 14) 1 ((27 / 5) * Real.log 2) = 0 := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_nine_fourteenths_one,
    stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- The discriminant vanishes at the explicit lower strength. -/
theorem stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_lower :
    stockOwnFoldDiscriminant 3 1 (9 / 14) 1 ((5 / 27) * Real.log 2) = 0 := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_nine_fourteenths_one,
    stockHoldLoss_three_one_nine_fourteenths_one]
  ring

/-- Both explicit derivative roots coalesce at `16 / 27` at the upper threshold. -/
theorem stockOwnFold_roots_three_one_nine_fourteenths_one_upper :
    stockOwnFoldUpperRoot 3 1 (9 / 14) 1 ((27 / 5) * Real.log 2) = 16 / 27 ∧
      stockOwnFoldLowerRoot 3 1 (9 / 14) 1 ((27 / 5) * Real.log 2) = 16 / 27 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_upper,
      stockUseLoss_three_one_nine_fourteenths_one,
      stockHoldLoss_three_one_nine_fourteenths_one]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_nine_fourteenths_one_upper,
      stockUseLoss_three_one_nine_fourteenths_one,
      stockHoldLoss_three_one_nine_fourteenths_one]
    field_simp [hlog]
    <;> ring

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_nine_fourteenths_one_of_lt
    {β : ℝ} (hβ : β < (27 / 5) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (9 / 14) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_nine_fourteenths_one]

end SafeAgents.StockChain.OwnFixedPoint.FoldExplicitInstances

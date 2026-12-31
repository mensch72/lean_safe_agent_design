import Trial.Power.OwnReference.FoldNormalForm
import Trial.Power.OwnReference.StockOwnGammaRSmallStrength

/-!
# A rational fold-threshold witness at `γh = 1/4`

In the positive slice `ζ = 1`, `η = 2`, `γr = 7/24`, both pure losses are
rational squares.  The two zero-discriminant strengths, their quadratic
double-root factorisations, and the below-threshold uniqueness consequence
are therefore available in closed form.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.QuarterFoldExplicitInstances

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

/-- The first loss constant in the quarter slice. -/
theorem stockLossS_quarter_one_two :
    stockLossS (1 / 4) 1 2 = 16 / 25 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg, Real.rpow_two]

/-- The second loss constant in the quarter slice. -/
theorem stockLossC_one_two :
    stockLossC 1 2 = 1 / 4 := by
  norm_num [stockLossC, Real.rpow_neg, Real.rpow_two]

/-- The pure hold loss is the square of `221 / 240`. -/
theorem stockHoldLoss_quarter_one_seven_twentyfourths_two :
    stockHoldLoss (1 / 4) 1 (7 / 24) 2 = 48841 / 57600 := by
  rw [stockHoldLoss_eq_formula, stockLossS_quarter_one_two, stockLossC_one_two]
  norm_num

/-- The pure use loss is the square of `121 / 120`. -/
theorem stockUseLoss_quarter_one_seven_twentyfourths_two :
    stockUseLoss (1 / 4) 1 (7 / 24) 2 = 14641 / 14400 := by
  rw [stockUseLoss_eq_formula, stockLossS_quarter_one_two]
  norm_num

/-- The square root of the pure hold loss is rational in this slice. -/
theorem sqrt_stockHoldLoss_quarter_one_seven_twentyfourths_two :
    Real.sqrt (stockHoldLoss (1 / 4) 1 (7 / 24) 2) = 221 / 240 := by
  rw [stockHoldLoss_quarter_one_seven_twentyfourths_two]
  rw [show (48841 / 57600 : ℝ) = (221 / 240) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The square root of the pure use loss is rational in this slice. -/
theorem sqrt_stockUseLoss_quarter_one_seven_twentyfourths_two :
    Real.sqrt (stockUseLoss (1 / 4) 1 (7 / 24) 2) = 121 / 120 := by
  rw [stockUseLoss_quarter_one_seven_twentyfourths_two]
  rw [show (14641 / 14400 : ℝ) = (121 / 120) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The upper zero-discriminant strength is exactly `463 / 21 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_quarter_one_seven_twentyfourths_two :
    stockOwnFoldStrengthThreshold (1 / 4) 1 (7 / 24) 2 =
      (463 / 21) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_quarter_one_seven_twentyfourths_two,
    sqrt_stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- The lower zero-discriminant strength is exactly `21 / 463 * log 2`. -/
theorem stockOwnFoldLowerStrengthThreshold_quarter_one_seven_twentyfourths_two :
    stockOwnFoldLowerStrengthThreshold (1 / 4) 1 (7 / 24) 2 =
      (21 / 463) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_quarter_one_seven_twentyfourths_two,
    sqrt_stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- At the upper threshold the fold quadratic is an explicit rational square. -/
theorem stockOwnFoldQuad_quarter_one_seven_twentyfourths_two_upper (x : ℝ) :
    stockOwnFoldQuad (1 / 4) 1 (7 / 24) 2 ((463 / 21) * Real.log 2) x =
      (Real.log 2 / 57600) * (463 * x - 242) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_quarter_one_seven_twentyfourths_two,
    stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- At the lower threshold the fold quadratic is also an explicit rational square. -/
theorem stockOwnFoldQuad_quarter_one_seven_twentyfourths_two_lower (x : ℝ) :
    stockOwnFoldQuad (1 / 4) 1 (7 / 24) 2 ((21 / 463) * Real.log 2) x =
      (Real.log 2 / 57600) * (21 * x - 242) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_quarter_one_seven_twentyfourths_two,
    stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- The discriminant vanishes at the explicit upper strength. -/
theorem stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_upper :
    stockOwnFoldDiscriminant (1 / 4) 1 (7 / 24) 2
      ((463 / 21) * Real.log 2) = 0 := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_quarter_one_seven_twentyfourths_two,
    stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- The discriminant vanishes at the explicit lower strength. -/
theorem stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_lower :
    stockOwnFoldDiscriminant (1 / 4) 1 (7 / 24) 2
      ((21 / 463) * Real.log 2) = 0 := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_quarter_one_seven_twentyfourths_two,
    stockHoldLoss_quarter_one_seven_twentyfourths_two]
  ring

/-- Both explicit derivative roots coalesce at `242 / 463` at the upper threshold. -/
theorem stockOwnFold_roots_quarter_one_seven_twentyfourths_two_upper :
    stockOwnFoldUpperRoot (1 / 4) 1 (7 / 24) 2
        ((463 / 21) * Real.log 2) = 242 / 463 ∧
      stockOwnFoldLowerRoot (1 / 4) 1 (7 / 24) 2
        ((463 / 21) * Real.log 2) = 242 / 463 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_upper,
      stockUseLoss_quarter_one_seven_twentyfourths_two,
      stockHoldLoss_quarter_one_seven_twentyfourths_two]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_upper,
      stockUseLoss_quarter_one_seven_twentyfourths_two,
      stockHoldLoss_quarter_one_seven_twentyfourths_two]
    field_simp [hlog]
    <;> ring

/-- Both explicit derivative roots coalesce at `242 / 21` at the lower threshold. -/
theorem stockOwnFold_roots_quarter_one_seven_twentyfourths_two_lower :
    stockOwnFoldUpperRoot (1 / 4) 1 (7 / 24) 2
        ((21 / 463) * Real.log 2) = 242 / 21 ∧
      stockOwnFoldLowerRoot (1 / 4) 1 (7 / 24) 2
        ((21 / 463) * Real.log 2) = 242 / 21 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_lower,
      stockUseLoss_quarter_one_seven_twentyfourths_two,
      stockHoldLoss_quarter_one_seven_twentyfourths_two]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_quarter_one_seven_twentyfourths_two_lower,
      stockUseLoss_quarter_one_seven_twentyfourths_two,
      stockHoldLoss_quarter_one_seven_twentyfourths_two]
    field_simp [hlog]
    <;> ring

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_quarter_one_seven_twentyfourths_two_of_lt
    {β : ℝ} (hβ : β < (463 / 21) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold (1 / 4) 1 (7 / 24) 2 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_quarter_one_seven_twentyfourths_two]

/-- The upper threshold is sharp for uniqueness: below it there is exactly one
own-reference fixed point for every nonnegative strength. -/
theorem existsUnique_stockOwnFixedPoint_quarter_one_seven_twentyfourths_two_of_lt
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < (463 / 21) * Real.log 2) :
    ∃! x, stockOwnFixedPoint (1 / 4) 1 (7 / 24) 2 β x := by
  apply existsUnique_stockOwnFixedPoint_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ0
  rwa [stockOwnFoldStrengthThreshold_quarter_one_seven_twentyfourths_two]

end SafeAgents.StockChain.OwnFixedPoint.QuarterFoldExplicitInstances

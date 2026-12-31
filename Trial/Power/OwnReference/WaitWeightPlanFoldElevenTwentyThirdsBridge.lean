import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# Wait-weight, round-loss and fold certificates at `γr = 11/23`

On the slice `(γh, ζ, γr, η) = (3, 1, 11/23, 1)`, the first two unit-rate
wait weights evaluate both pure stock losses as rational squares.  The same
values are the terminal-inclusive losses of the two pure three-date round
profiles.  We also compute the mixed own-reference loss, the loss ratio, both
zero-discriminant strengths, their gap, and the associated double-root quadratic
certificates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ElevenTwentyThirdsWaitWeightPlanFoldBridge

open Finset SafeAgents SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates -/

theorem waitWeight_eleven_twentythirds_one :
    waitWeight 1 (11 / 23 : ℝ) 1 = 34 / 23 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_eleven_twentythirds_two :
    waitWeight 1 (11 / 23 : ℝ) 2 = 903 / 529 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

/-! ## Pure stock losses and their terminal-inclusive round forms -/

theorem stockHoldLoss_three_one_eleven_twentythirds_one :
    stockHoldLoss 3 1 (11 / 23 : ℝ) 1 = 256 / 529 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_eleven_twentythirds_one :
    stockUseLoss 3 1 (11 / 23 : ℝ) 1 = 2025 / 2116 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

/-- The pure hold stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_hold_three_one_eleven_twentythirds_one :
    roundLossThrough (11 / 23 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      256 / 529 := by
  have h : roundLossThrough (11 / 23 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 256 / 529 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_eleven_twentythirds_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_use_three_one_eleven_twentythirds_one :
    roundLossThrough (11 / 23 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      2025 / 2116 := by
  have h : roundLossThrough (11 / 23 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 2025 / 2116 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_eleven_twentythirds_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the convex combination of the two
explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_eleven_twentythirds_one (x : ℝ) :
    stockOwnLoss 3 1 (11 / 23 : ℝ) 1 x =
      x * roundLossThrough (11 / 23 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (11 / 23 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_eleven_twentythirds_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (11 / 23 : ℝ) 1 x =
      x * (256 / 529 : ℝ) + (1 - x) * (2025 / 2116 : ℝ) := by
  rw [stockOwnLoss_three_one_eleven_twentythirds_one,
    roundLossThrough_hold_three_one_eleven_twentythirds_one,
    roundLossThrough_use_three_one_eleven_twentythirds_one]

/-- The own reference itself is the negative binary logarithm of the same
explicit convex combination. -/
theorem stockOwnRef_three_one_eleven_twentythirds_one (x : ℝ) :
    stockOwnRef 3 1 (11 / 23 : ℝ) 1 x =
      -Real.logb 2 (x * (256 / 529 : ℝ) + (1 - x) * (2025 / 2116 : ℝ)) := by
  rw [stockOwnRef_eq_roundLossThrough_mix]
  norm_num only [div_one]
  rw [roundLossThrough_hold_three_one_eleven_twentythirds_one,
    roundLossThrough_use_three_one_eleven_twentythirds_one]

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_eleven_twentythirds_one :
    stockOwnLossRatio 3 1 (11 / 23 : ℝ) 1 = 1024 / 2025 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_eleven_twentythirds_one,
    stockUseLoss_three_one_eleven_twentythirds_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_eleven_twentythirds_one :
    Real.sqrt (stockHoldLoss 3 1 (11 / 23 : ℝ) 1) = 16 / 23 := by
  rw [stockHoldLoss_three_one_eleven_twentythirds_one]
  rw [show (256 / 529 : ℝ) = (16 / 23) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_eleven_twentythirds_one :
    Real.sqrt (stockUseLoss 3 1 (11 / 23 : ℝ) 1) = 45 / 46 := by
  rw [stockUseLoss_three_one_eleven_twentythirds_one]
  rw [show (2025 / 2116 : ℝ) = (45 / 46) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockOwnLossRatio_three_one_eleven_twentythirds_one :
    Real.sqrt (stockOwnLossRatio 3 1 (11 / 23 : ℝ) 1) = 32 / 45 := by
  rw [stockOwnLossRatio_three_one_eleven_twentythirds_one]
  rw [show (1024 / 2025 : ℝ) = (32 / 45) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_eleven_twentythirds_one :
    stockOwnFoldStrengthThreshold 3 1 (11 / 23 : ℝ) 1 =
      (77 / 13) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_eleven_twentythirds_one,
    sqrt_stockHoldLoss_three_one_eleven_twentythirds_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_twentythirds_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (11 / 23 : ℝ) 1 =
      (13 / 77) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_eleven_twentythirds_one,
    sqrt_stockHoldLoss_three_one_eleven_twentythirds_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_eleven_twentythirds_one :
    stockOwnFoldThresholdGap 3 1 (11 / 23 : ℝ) 1 =
      (5760 / 1001) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_eleven_twentythirds_one,
    stockOwnFoldLowerStrengthThreshold_three_one_eleven_twentythirds_one]
  ring

/-- The two explicit strengths straddle `log 2`. -/
theorem stockOwnFoldThresholds_three_one_eleven_twentythirds_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (11 / 23 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (11 / 23 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_eleven_twentythirds_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_eleven_twentythirds_one]
    nlinarith

theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_twentythirds_one_lt_upper :
    stockOwnFoldLowerStrengthThreshold 3 1 (11 / 23 : ℝ) 1 <
      stockOwnFoldStrengthThreshold 3 1 (11 / 23 : ℝ) 1 :=
  stockOwnFoldThresholds_three_one_eleven_twentythirds_one_separated.1.trans
    stockOwnFoldThresholds_three_one_eleven_twentythirds_one_separated.2

/-- A quantitative gap certificate strictly stronger than `5 * log 2`. -/
theorem twentyThreeQuarters_log_two_lt_stockOwnFoldThresholdGap_three_one_eleven_twentythirds_one :
    (23 / 4) * Real.log 2 <
      stockOwnFoldThresholdGap 3 1 (11 / 23 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_eleven_twentythirds_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ## Double-root quadratics and the discriminant factorization -/

theorem stockOwnFoldQuad_three_one_eleven_twentythirds_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (11 / 23 : ℝ) 1 ((77 / 13) * Real.log 2) x =
      (Real.log 2 / 2116) * (77 * x - 45) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_eleven_twentythirds_one,
    stockHoldLoss_three_one_eleven_twentythirds_one]
  ring

theorem stockOwnFoldQuad_three_one_eleven_twentythirds_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (11 / 23 : ℝ) 1 ((13 / 77) * Real.log 2) x =
      (Real.log 2 / 2116) * (13 * x - 45) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_eleven_twentythirds_one,
    stockHoldLoss_three_one_eleven_twentythirds_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (11 / 23 : ℝ) 1 β =
      (1001 / 2116 : ℝ) ^ 2 *
        (β - (77 / 13) * Real.log 2) *
          (β - (13 / 77) * Real.log 2) := by
  rw [stockOwnFoldDiscriminant_eq_threshold_factors
    (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnFoldStrengthThreshold_three_one_eleven_twentythirds_one,
    stockOwnFoldLowerStrengthThreshold_three_one_eleven_twentythirds_one,
    stockUseLoss_three_one_eleven_twentythirds_one,
    stockHoldLoss_three_one_eleven_twentythirds_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_upper :
    stockOwnFoldDiscriminant 3 1 (11 / 23 : ℝ) 1
      ((77 / 13) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_lower :
    stockOwnFoldDiscriminant 3 1 (11 / 23 : ℝ) 1
      ((13 / 77) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_log_two :
    stockOwnFoldDiscriminant 3 1 (11 / 23 : ℝ) 1 (Real.log 2) =
      -(256256 / 279841 : ℝ) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (11 / 23 : ℝ) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (256256 / 279841 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  linarith

/-- At the upper threshold both explicit derivative roots coalesce at
`45 / 77`. -/
theorem stockOwnFold_roots_three_one_eleven_twentythirds_one_upper :
    stockOwnFoldUpperRoot 3 1 (11 / 23 : ℝ) 1
        ((77 / 13) * Real.log 2) = 45 / 77 ∧
      stockOwnFoldLowerRoot 3 1 (11 / 23 : ℝ) 1
        ((77 / 13) * Real.log 2) = 45 / 77 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_upper,
      stockUseLoss_three_one_eleven_twentythirds_one,
      stockHoldLoss_three_one_eleven_twentythirds_one]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_upper,
      stockUseLoss_three_one_eleven_twentythirds_one,
      stockHoldLoss_three_one_eleven_twentythirds_one]
    field_simp [hlog]
    <;> ring

/-- At the lower threshold both explicit derivative roots coalesce at
`45 / 13`. -/
theorem stockOwnFold_roots_three_one_eleven_twentythirds_one_lower :
    stockOwnFoldUpperRoot 3 1 (11 / 23 : ℝ) 1
        ((13 / 77) * Real.log 2) = 45 / 13 ∧
      stockOwnFoldLowerRoot 3 1 (11 / 23 : ℝ) 1
        ((13 / 77) * Real.log 2) = 45 / 13 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_lower,
      stockUseLoss_three_one_eleven_twentythirds_one,
      stockHoldLoss_three_one_eleven_twentythirds_one]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_eleven_twentythirds_one_lower,
      stockUseLoss_three_one_eleven_twentythirds_one,
      stockHoldLoss_three_one_eleven_twentythirds_one]
    field_simp [hlog]
    <;> ring

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_eleven_twentythirds_one_of_lt
    {β : ℝ} (hβ : β < (77 / 13) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (11 / 23 : ℝ) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_eleven_twentythirds_one]

end SafeAgents.StockChain.OwnFixedPoint.ElevenTwentyThirdsWaitWeightPlanFoldBridge

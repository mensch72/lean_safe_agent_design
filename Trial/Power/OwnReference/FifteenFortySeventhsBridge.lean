import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / plan / fold / `Par` bridge at `15/47`

On the slice `(γh, ζ, γr, η) = (3, 1, 15/47, 1)`, the first two unit-rate
wait weights evaluate both pure stock losses as rational squares.  The same
values are the terminal-inclusive losses of the two pure three-date round
profiles.  We also specialise the own-reference/`Par` bridge, and compute the
mixed loss, loss ratio, square roots, fold thresholds, discriminant factorisation
and double-root quadratics in closed form.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FifteenFortySeventhsBridge

open Finset SafeAgents SafeAgents.Constrained SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates at `γr = 15/47` -/

theorem waitWeight_fifteen_fortysevenths_one :
    waitWeight 1 (15 / 47 : ℝ) 1 = 62 / 47 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_fifteen_fortysevenths_two :
    waitWeight 1 (15 / 47 : ℝ) 2 = 3139 / 2209 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

/-! ## Pure stock losses and their terminal-inclusive round forms -/

theorem stockHoldLoss_three_one_fifteen_fortysevenths_one :
    stockHoldLoss 3 1 (15 / 47 : ℝ) 1 = 841 / 2209 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_fifteen_fortysevenths_one :
    stockUseLoss 3 1 (15 / 47 : ℝ) 1 = 5929 / 8836 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

/-- The pure hold stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_hold_three_one_fifteen_fortysevenths_one :
    roundLossThrough (15 / 47 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      841 / 2209 := by
  have h : roundLossThrough (15 / 47 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 841 / 2209 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_fifteen_fortysevenths_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_use_three_one_fifteen_fortysevenths_one :
    roundLossThrough (15 / 47 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      5929 / 8836 := by
  have h : roundLossThrough (15 / 47 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 5929 / 8836 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_fifteen_fortysevenths_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the convex combination of the two
explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_fifteen_fortysevenths_one (x : ℝ) :
    stockOwnLoss 3 1 (15 / 47 : ℝ) 1 x =
      x * roundLossThrough (15 / 47 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (15 / 47 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_fifteen_fortysevenths_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (15 / 47 : ℝ) 1 x =
      x * (841 / 2209 : ℝ) + (1 - x) * (5929 / 8836 : ℝ) := by
  rw [stockOwnLoss_three_one_fifteen_fortysevenths_one,
    roundLossThrough_hold_three_one_fifteen_fortysevenths_one,
    roundLossThrough_use_three_one_fifteen_fortysevenths_one]

/-- A single-fraction form of the same mixed loss. -/
theorem stockOwnLoss_three_one_fifteen_fortysevenths_one_affine (x : ℝ) :
    stockOwnLoss 3 1 (15 / 47 : ℝ) 1 x = (5929 - 2565 * x) / 8836 := by
  rw [stockOwnLoss_three_one_fifteen_fortysevenths_one_closed]
  ring

/-- The own reference is the negative binary logarithm of the explicit
convex combination. -/
theorem stockOwnRef_three_one_fifteen_fortysevenths_one (x : ℝ) :
    stockOwnRef 3 1 (15 / 47 : ℝ) 1 x =
      -Real.logb 2
        (x * (841 / 2209 : ℝ) + (1 - x) * (5929 / 8836 : ℝ)) := by
  rw [stockOwnRef_eq_roundLossThrough_mix]
  norm_num only [div_one]
  rw [roundLossThrough_hold_three_one_fifteen_fortysevenths_one,
    roundLossThrough_use_three_one_fifteen_fortysevenths_one]

/-! ## The concrete own-reference/`Par` bridge -/

theorem stockOwnNext_three_one_fifteen_fortysevenths_one_eq_parLaw (β x : ℝ) :
    stockOwnNext 3 1 (15 / 47 : ℝ) 1 β x =
      (stockOwnParAt β (stockOwnRef 3 1 (15 / 47 : ℝ) 1 x)).law
        (stockOwnChoice 3 1 (15 / 47 : ℝ) 1)
        (stockOwnRef 3 1 (15 / 47 : ℝ) 1 x) true := by
  exact stockOwnNext_eq_parLaw 3 1 (15 / 47 : ℝ) 1 β x

theorem stockOwnNext_odds_three_one_fifteen_fortysevenths_one (β x : ℝ) :
    stockOwnNext 3 1 (15 / 47 : ℝ) 1 β x /
        (1 - stockOwnNext 3 1 (15 / 47 : ℝ) 1 β x) =
      Real.exp (β * stockRefGap (stockOwnRef 3 1 (15 / 47 : ℝ) 1 x)
        (stockHoldAfter 3 1 (15 / 47 : ℝ) 1) (stockUseAfter (15 / 47 : ℝ))) := by
  exact stockOwnNext_odds 3 1 (15 / 47 : ℝ) 1 β x

theorem stockOwnFixedPoint_three_one_fifteen_fortysevenths_one_iff_parOwn
    {β x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnFixedPoint 3 1 (15 / 47 : ℝ) 1 β x ↔
      own (stockOwnParAt β (stockOwnRef 3 1 (15 / 47 : ℝ) 1 x))
        (stockOwnChoice 3 1 (15 / 47 : ℝ) 1)
        (stockOwnRef 3 1 (15 / 47 : ℝ) 1 x) := by
  exact stockOwnFixedPoint_iff_parOwn (by norm_num) (by norm_num) (by norm_num) β hx

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_fifteen_fortysevenths_one :
    stockOwnLossRatio 3 1 (15 / 47 : ℝ) 1 = 3364 / 5929 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_fifteen_fortysevenths_one,
    stockUseLoss_three_one_fifteen_fortysevenths_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_fifteen_fortysevenths_one :
    Real.sqrt (stockHoldLoss 3 1 (15 / 47 : ℝ) 1) = 29 / 47 := by
  rw [stockHoldLoss_three_one_fifteen_fortysevenths_one]
  rw [show (841 / 2209 : ℝ) = (29 / 47) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_fifteen_fortysevenths_one :
    Real.sqrt (stockUseLoss 3 1 (15 / 47 : ℝ) 1) = 77 / 94 := by
  rw [stockUseLoss_three_one_fifteen_fortysevenths_one]
  rw [show (5929 / 8836 : ℝ) = (77 / 94) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnLossRatio_three_one_fifteen_fortysevenths_one_eq_sq :
    stockOwnLossRatio 3 1 (15 / 47 : ℝ) 1 = (58 / 77 : ℝ) ^ 2 := by
  rw [stockOwnLossRatio_three_one_fifteen_fortysevenths_one]
  norm_num

theorem sqrt_stockOwnLossRatio_three_one_fifteen_fortysevenths_one :
    Real.sqrt (stockOwnLossRatio 3 1 (15 / 47 : ℝ) 1) = 58 / 77 := by
  rw [stockOwnLossRatio_three_one_fifteen_fortysevenths_one]
  rw [show (3364 / 5929 : ℝ) = (58 / 77) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one :
    stockOwnFoldStrengthThreshold 3 1 (15 / 47 : ℝ) 1 =
      (135 / 19) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fifteen_fortysevenths_one,
    sqrt_stockHoldLoss_three_one_fifteen_fortysevenths_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_fifteen_fortysevenths_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (15 / 47 : ℝ) 1 =
      (19 / 135) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fifteen_fortysevenths_one,
    sqrt_stockHoldLoss_three_one_fifteen_fortysevenths_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one :
    stockOwnFoldThresholdGap 3 1 (15 / 47 : ℝ) 1 =
      (17864 / 2565) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_fifteen_fortysevenths_one]
  ring

/-- The two explicit strengths straddle `log 2`. -/
theorem stockOwnFoldThresholds_three_one_fifteen_fortysevenths_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (15 / 47 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (15 / 47 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_fifteen_fortysevenths_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one]
    nlinarith

theorem stockOwnFoldThresholds_three_one_fifteen_fortysevenths_one_product :
    stockOwnFoldStrengthThreshold 3 1 (15 / 47 : ℝ) 1 *
        stockOwnFoldLowerStrengthThreshold 3 1 (15 / 47 : ℝ) 1 =
      (Real.log 2) ^ 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_fifteen_fortysevenths_one]
  ring

theorem five_log_two_lt_stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one :
    5 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (15 / 47 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem six_log_two_lt_stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one :
    6 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (15 / 47 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_fifteen_fortysevenths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ## Discriminant factorisation and double-root quadratics -/

theorem stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (15 / 47 : ℝ) 1 β =
      (2565 / 8836 : ℝ) ^ 2 *
        (β - (135 / 19) * Real.log 2) *
          (β - (19 / 135) * Real.log 2) := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_fifteen_fortysevenths_one,
    stockHoldLoss_three_one_fifteen_fortysevenths_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_upper :
    stockOwnFoldDiscriminant 3 1 (15 / 47 : ℝ) 1
      ((135 / 19) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_lower :
    stockOwnFoldDiscriminant 3 1 (15 / 47 : ℝ) 1
      ((19 / 135) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_log_two :
    stockOwnFoldDiscriminant 3 1 (15 / 47 : ℝ) 1 (Real.log 2) =
      -(2157165 / 4879681 : ℝ) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (15 / 47 : ℝ) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (2157165 / 4879681 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  linarith

theorem stockOwnFoldQuad_three_one_fifteen_fortysevenths_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (15 / 47 : ℝ) 1 ((135 / 19) * Real.log 2) x =
      (Real.log 2 / 8836) * (135 * x - 77) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_fifteen_fortysevenths_one,
    stockHoldLoss_three_one_fifteen_fortysevenths_one]
  ring

theorem stockOwnFoldQuad_three_one_fifteen_fortysevenths_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (15 / 47 : ℝ) 1 ((19 / 135) * Real.log 2) x =
      (Real.log 2 / 8836) * (19 * x - 77) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_fifteen_fortysevenths_one,
    stockHoldLoss_three_one_fifteen_fortysevenths_one]
  ring

/-- At the upper threshold both explicit derivative roots coalesce at
`77 / 135`. -/
theorem stockOwnFold_roots_three_one_fifteen_fortysevenths_one_upper :
    stockOwnFoldUpperRoot 3 1 (15 / 47 : ℝ) 1
        ((135 / 19) * Real.log 2) = 77 / 135 ∧
      stockOwnFoldLowerRoot 3 1 (15 / 47 : ℝ) 1
        ((135 / 19) * Real.log 2) = 77 / 135 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_upper,
      stockUseLoss_three_one_fifteen_fortysevenths_one,
      stockHoldLoss_three_one_fifteen_fortysevenths_one]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_upper,
      stockUseLoss_three_one_fifteen_fortysevenths_one,
      stockHoldLoss_three_one_fifteen_fortysevenths_one]
    field_simp [hlog]
    <;> ring

/-- At the lower threshold both explicit derivative roots coalesce at
`77 / 19`. -/
theorem stockOwnFold_roots_three_one_fifteen_fortysevenths_one_lower :
    stockOwnFoldUpperRoot 3 1 (15 / 47 : ℝ) 1
        ((19 / 135) * Real.log 2) = 77 / 19 ∧
      stockOwnFoldLowerRoot 3 1 (15 / 47 : ℝ) 1
        ((19 / 135) * Real.log 2) = 77 / 19 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_lower,
      stockUseLoss_three_one_fifteen_fortysevenths_one,
      stockHoldLoss_three_one_fifteen_fortysevenths_one]
    field_simp [hlog]
    <;> ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_fifteen_fortysevenths_one_lower,
      stockUseLoss_three_one_fifteen_fortysevenths_one,
      stockHoldLoss_three_one_fifteen_fortysevenths_one]
    field_simp [hlog]
    <;> ring

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_fifteen_fortysevenths_one_of_lt
    {β : ℝ} (hβ : β < (135 / 19) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (15 / 47 : ℝ) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_fifteen_fortysevenths_one]

end SafeAgents.StockChain.OwnFixedPoint.FifteenFortySeventhsBridge

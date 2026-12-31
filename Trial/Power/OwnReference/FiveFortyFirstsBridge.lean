import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / plan / fold / `Par` bridge at `5/41`

On the slice `(γh, ζ, γr, η) = (3, 1, 5/41, 1)`, the first unit-rate wait
weights evaluate both pure stock losses as rational squares.  The conic
`2 r^2 + r + 1` is the square `(44/41)^2` at `r = 5/41`, so the hold loss is
`(22/41)^2` and the use loss is `(51/82)^2`.  The same values are the
terminal-inclusive losses of the two pure three-date round profiles.  We
specialise the own-reference/`Par` bridge, and compute the mixed loss, loss
ratio, square roots, fold thresholds, threshold gap, discriminant
factorisation and double-root quadratics in closed form.  We also record the
third wait weight, the exact half-mixture own reference, and a two-sided
rational window for the threshold gap.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FiveFortyFirstsBridge

open Finset SafeAgents SafeAgents.Constrained SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates at `γr = 5/41` -/

theorem waitWeight_five_fortyfirsts_one :
    waitWeight 1 (5 / 41 : ℝ) 1 = 46 / 41 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_five_fortyfirsts_two :
    waitWeight 1 (5 / 41 : ℝ) 2 = 1911 / 1681 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

theorem waitWeight_five_fortyfirsts_three :
    waitWeight 1 (5 / 41 : ℝ) 3 = 78476 / 68921 := by
  norm_num [waitWeight, Finset.sum_range_succ]

/-! ## The conic-square certificate and pure stock losses -/

/-- The conic `2 r^2 + r + 1` is a rational square at `r = 5/41`. -/
theorem two_mul_sq_add_add_one_five_fortyfirsts :
    2 * (5 / 41 : ℝ) ^ 2 + 5 / 41 + 1 = (44 / 41) ^ 2 := by
  norm_num

theorem stockHoldLoss_three_one_five_fortyfirsts_one :
    stockHoldLoss 3 1 (5 / 41 : ℝ) 1 = 484 / 1681 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_five_fortyfirsts_one :
    stockUseLoss 3 1 (5 / 41 : ℝ) 1 = 2601 / 6724 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

theorem stockHoldLoss_three_one_five_fortyfirsts_one_eq_sq :
    stockHoldLoss 3 1 (5 / 41 : ℝ) 1 = (22 / 41 : ℝ) ^ 2 := by
  rw [stockHoldLoss_three_one_five_fortyfirsts_one]
  norm_num

theorem stockUseLoss_three_one_five_fortyfirsts_one_eq_sq :
    stockUseLoss 3 1 (5 / 41 : ℝ) 1 = (51 / 82 : ℝ) ^ 2 := by
  rw [stockUseLoss_three_one_five_fortyfirsts_one]
  norm_num

/-- The pure hold stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_hold_three_one_five_fortyfirsts_one :
    roundLossThrough (5 / 41 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      484 / 1681 := by
  have h : roundLossThrough (5 / 41 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 484 / 1681 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_five_fortyfirsts_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_use_three_one_five_fortyfirsts_one :
    roundLossThrough (5 / 41 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      2601 / 6724 := by
  have h : roundLossThrough (5 / 41 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 2601 / 6724 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_five_fortyfirsts_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the convex combination of the two
explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_five_fortyfirsts_one (x : ℝ) :
    stockOwnLoss 3 1 (5 / 41 : ℝ) 1 x =
      x * roundLossThrough (5 / 41 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (5 / 41 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_five_fortyfirsts_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (5 / 41 : ℝ) 1 x =
      x * (484 / 1681 : ℝ) + (1 - x) * (2601 / 6724 : ℝ) := by
  rw [stockOwnLoss_three_one_five_fortyfirsts_one,
    roundLossThrough_hold_three_one_five_fortyfirsts_one,
    roundLossThrough_use_three_one_five_fortyfirsts_one]

/-- A single-fraction form of the same mixed loss. -/
theorem stockOwnLoss_three_one_five_fortyfirsts_one_affine (x : ℝ) :
    stockOwnLoss 3 1 (5 / 41 : ℝ) 1 x = (2601 - 665 * x) / 6724 := by
  rw [stockOwnLoss_three_one_five_fortyfirsts_one_closed]
  ring

/-- The mixed own loss at the balanced mixture `x = 1/2`. -/
theorem stockOwnLoss_three_one_five_fortyfirsts_one_half :
    stockOwnLoss 3 1 (5 / 41 : ℝ) 1 (1 / 2) = 4537 / 13448 := by
  rw [stockOwnLoss_three_one_five_fortyfirsts_one_affine]
  norm_num

/-- The own reference is the negative binary logarithm of the explicit
convex combination. -/
theorem stockOwnRef_three_one_five_fortyfirsts_one (x : ℝ) :
    stockOwnRef 3 1 (5 / 41 : ℝ) 1 x =
      -Real.logb 2
        (x * (484 / 1681 : ℝ) + (1 - x) * (2601 / 6724 : ℝ)) := by
  rw [stockOwnRef_eq_roundLossThrough_mix]
  norm_num only [div_one]
  rw [roundLossThrough_hold_three_one_five_fortyfirsts_one,
    roundLossThrough_use_three_one_five_fortyfirsts_one]

/-- The own reference at the balanced mixture `x = 1/2`. -/
theorem stockOwnRef_three_one_five_fortyfirsts_one_half :
    stockOwnRef 3 1 (5 / 41 : ℝ) 1 (1 / 2) =
      -Real.logb 2 (4537 / 13448) := by
  rw [stockOwnRef_three_one_five_fortyfirsts_one]
  norm_num

/-! ## The concrete own-reference/`Par` bridge -/

theorem stockOwnNext_three_one_five_fortyfirsts_one_eq_parLaw (β x : ℝ) :
    stockOwnNext 3 1 (5 / 41 : ℝ) 1 β x =
      (stockOwnParAt β (stockOwnRef 3 1 (5 / 41 : ℝ) 1 x)).law
        (stockOwnChoice 3 1 (5 / 41 : ℝ) 1)
        (stockOwnRef 3 1 (5 / 41 : ℝ) 1 x) true := by
  exact stockOwnNext_eq_parLaw 3 1 (5 / 41 : ℝ) 1 β x

theorem stockOwnNext_odds_three_one_five_fortyfirsts_one (β x : ℝ) :
    stockOwnNext 3 1 (5 / 41 : ℝ) 1 β x /
        (1 - stockOwnNext 3 1 (5 / 41 : ℝ) 1 β x) =
      Real.exp (β * stockRefGap (stockOwnRef 3 1 (5 / 41 : ℝ) 1 x)
        (stockHoldAfter 3 1 (5 / 41 : ℝ) 1) (stockUseAfter (5 / 41 : ℝ))) := by
  exact stockOwnNext_odds 3 1 (5 / 41 : ℝ) 1 β x

theorem stockOwnFixedPoint_three_one_five_fortyfirsts_one_iff_parOwn
    {β x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnFixedPoint 3 1 (5 / 41 : ℝ) 1 β x ↔
      own (stockOwnParAt β (stockOwnRef 3 1 (5 / 41 : ℝ) 1 x))
        (stockOwnChoice 3 1 (5 / 41 : ℝ) 1)
        (stockOwnRef 3 1 (5 / 41 : ℝ) 1 x) := by
  exact stockOwnFixedPoint_iff_parOwn (by norm_num) (by norm_num) (by norm_num) β hx

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_five_fortyfirsts_one :
    stockOwnLossRatio 3 1 (5 / 41 : ℝ) 1 = 1936 / 2601 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_five_fortyfirsts_one,
    stockUseLoss_three_one_five_fortyfirsts_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_five_fortyfirsts_one :
    Real.sqrt (stockHoldLoss 3 1 (5 / 41 : ℝ) 1) = 22 / 41 := by
  rw [stockHoldLoss_three_one_five_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_five_fortyfirsts_one :
    Real.sqrt (stockUseLoss 3 1 (5 / 41 : ℝ) 1) = 51 / 82 := by
  rw [stockUseLoss_three_one_five_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnLossRatio_three_one_five_fortyfirsts_one_eq_sq :
    stockOwnLossRatio 3 1 (5 / 41 : ℝ) 1 = (44 / 51 : ℝ) ^ 2 := by
  rw [stockOwnLossRatio_three_one_five_fortyfirsts_one]
  norm_num

theorem sqrt_stockOwnLossRatio_three_one_five_fortyfirsts_one :
    Real.sqrt (stockOwnLossRatio 3 1 (5 / 41 : ℝ) 1) = 44 / 51 := by
  rw [stockOwnLossRatio_three_one_five_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one :
    stockOwnFoldStrengthThreshold 3 1 (5 / 41 : ℝ) 1 =
      (95 / 7) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_five_fortyfirsts_one,
    sqrt_stockHoldLoss_three_one_five_fortyfirsts_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_five_fortyfirsts_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (5 / 41 : ℝ) 1 =
      (7 / 95) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_five_fortyfirsts_one,
    sqrt_stockHoldLoss_three_one_five_fortyfirsts_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one :
    stockOwnFoldThresholdGap 3 1 (5 / 41 : ℝ) 1 =
      (8976 / 665) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one,
    stockOwnFoldLowerStrengthThreshold_three_one_five_fortyfirsts_one]
  ring

/-- The two explicit strengths straddle `log 2`. -/
theorem stockOwnFoldThresholds_three_one_five_fortyfirsts_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (5 / 41 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (5 / 41 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_five_fortyfirsts_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one]
    nlinarith

theorem stockOwnFoldThresholds_three_one_five_fortyfirsts_one_product :
    stockOwnFoldStrengthThreshold 3 1 (5 / 41 : ℝ) 1 *
        stockOwnFoldLowerStrengthThreshold 3 1 (5 / 41 : ℝ) 1 =
      (Real.log 2) ^ 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one,
    stockOwnFoldLowerStrengthThreshold_three_one_five_fortyfirsts_one]
  ring

/-- The threshold gap exceeds thirteen copies of `log 2`. -/
theorem thirteen_log_two_lt_stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one :
    13 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (5 / 41 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- The threshold gap is strictly below `(27/2) log 2`. -/
theorem stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one_lt_twentyseven_halves :
    stockOwnFoldThresholdGap 3 1 (5 / 41 : ℝ) 1 < (27 / 2) * Real.log 2 := by
  rw [stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- A two-sided rational window for the threshold gap. -/
theorem stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one_window :
    13 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (5 / 41 : ℝ) 1 ∧
      stockOwnFoldThresholdGap 3 1 (5 / 41 : ℝ) 1 < (27 / 2) * Real.log 2 :=
  ⟨thirteen_log_two_lt_stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one,
    stockOwnFoldThresholdGap_three_one_five_fortyfirsts_one_lt_twentyseven_halves⟩

/-! ## Discriminant factorisation and double-root quadratics -/

theorem stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (5 / 41 : ℝ) 1 β =
      (665 / 6724 : ℝ) ^ 2 *
        (β - (95 / 7) * Real.log 2) *
          (β - (7 / 95) * Real.log 2) := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_five_fortyfirsts_one,
    stockHoldLoss_three_one_five_fortyfirsts_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_upper :
    stockOwnFoldDiscriminant 3 1 (5 / 41 : ℝ) 1
      ((95 / 7) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_lower :
    stockOwnFoldDiscriminant 3 1 (5 / 41 : ℝ) 1
      ((7 / 95) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_log_two :
    stockOwnFoldDiscriminant 3 1 (5 / 41 : ℝ) 1 (Real.log 2) =
      -(321860 / 2825761 : ℝ) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (5 / 41 : ℝ) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (321860 / 2825761 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  linarith

theorem stockOwnFoldQuad_three_one_five_fortyfirsts_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (5 / 41 : ℝ) 1 ((95 / 7) * Real.log 2) x =
      (Real.log 2 / 6724) * (95 * x - 51) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_five_fortyfirsts_one,
    stockHoldLoss_three_one_five_fortyfirsts_one]
  ring

theorem stockOwnFoldQuad_three_one_five_fortyfirsts_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (5 / 41 : ℝ) 1 ((7 / 95) * Real.log 2) x =
      (Real.log 2 / 6724) * (7 * x - 51) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_five_fortyfirsts_one,
    stockHoldLoss_three_one_five_fortyfirsts_one]
  ring

/-- At the upper threshold both explicit derivative roots coalesce at
`51 / 95`. -/
theorem stockOwnFold_roots_three_one_five_fortyfirsts_one_upper :
    stockOwnFoldUpperRoot 3 1 (5 / 41 : ℝ) 1
        ((95 / 7) * Real.log 2) = 51 / 95 ∧
      stockOwnFoldLowerRoot 3 1 (5 / 41 : ℝ) 1
        ((95 / 7) * Real.log 2) = 51 / 95 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_upper,
      stockUseLoss_three_one_five_fortyfirsts_one,
      stockHoldLoss_three_one_five_fortyfirsts_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_upper,
      stockUseLoss_three_one_five_fortyfirsts_one,
      stockHoldLoss_three_one_five_fortyfirsts_one]
    field_simp [hlog]
    ring

/-- At the lower threshold both explicit derivative roots coalesce at
`51 / 7`. -/
theorem stockOwnFold_roots_three_one_five_fortyfirsts_one_lower :
    stockOwnFoldUpperRoot 3 1 (5 / 41 : ℝ) 1
        ((7 / 95) * Real.log 2) = 51 / 7 ∧
      stockOwnFoldLowerRoot 3 1 (5 / 41 : ℝ) 1
        ((7 / 95) * Real.log 2) = 51 / 7 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_lower,
      stockUseLoss_three_one_five_fortyfirsts_one,
      stockHoldLoss_three_one_five_fortyfirsts_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_five_fortyfirsts_one_lower,
      stockUseLoss_three_one_five_fortyfirsts_one,
      stockHoldLoss_three_one_five_fortyfirsts_one]
    field_simp [hlog]
    ring

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_five_fortyfirsts_one_of_lt
    {β : ℝ} (hβ : β < (95 / 7) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (5 / 41 : ℝ) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_five_fortyfirsts_one]

/-- At the lower threshold there is no middle fold either, since both
coalesced derivative roots lie outside the open unit interval. -/
theorem not_exists_stockOwnMiddleFold_three_one_five_fortyfirsts_one_at_lower :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (5 / 41 : ℝ) 1
      ((7 / 95) * Real.log 2) x := by
  apply not_exists_stockOwnMiddleFold_three_one_five_fortyfirsts_one_of_lt
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end SafeAgents.StockChain.OwnFixedPoint.FiveFortyFirstsBridge

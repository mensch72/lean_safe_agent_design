import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / plan / fold / `Par` bridge at `32/41`

On the slice `(γh, ζ, γr, η) = (3, 1, 32/41, 1)`, the first unit-rate wait
weights evaluate both pure stock losses as rational squares.  The conic
`2 r^2 + r + 1` is the square `(71/41)^2` at `r = 32/41`, so the hold loss is
`(71/82)^2` and the use loss is `(105/82)^2`.  The same values are the
terminal-inclusive losses of the two pure three-date round profiles.  We
specialise the own-reference/`Par` bridge, and compute the mixed loss, loss
ratio, square roots, fold thresholds, threshold gap, discriminant factorisation
and double-root quadratics in closed form.  We also record the third wait
weight, the exact half-mixture own reference, the exact location of any
candidate middle fold at either threshold, and a two-sided rational window for
the threshold gap.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ThirtyTwoFortyFirstsBridge

open Finset SafeAgents SafeAgents.Constrained SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates at `γr = 32/41` -/

theorem waitWeight_thirtytwo_fortyfirsts_one :
    waitWeight 1 (32 / 41 : ℝ) 1 = 73 / 41 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_thirtytwo_fortyfirsts_two :
    waitWeight 1 (32 / 41 : ℝ) 2 = 4017 / 1681 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

theorem waitWeight_thirtytwo_fortyfirsts_three :
    waitWeight 1 (32 / 41 : ℝ) 3 = 197465 / 68921 := by
  norm_num [waitWeight, Finset.sum_range_succ]

/-! ## The conic-square certificate and pure stock losses -/

/-- The conic `2 r^2 + r + 1` is a rational square at `r = 32/41`. -/
theorem two_mul_sq_add_add_one_thirtytwo_fortyfirsts :
    2 * (32 / 41 : ℝ) ^ 2 + 32 / 41 + 1 = (71 / 41) ^ 2 := by
  norm_num

theorem stockHoldLoss_three_one_thirtytwo_fortyfirsts_one :
    stockHoldLoss 3 1 (32 / 41 : ℝ) 1 = 5041 / 6724 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_thirtytwo_fortyfirsts_one :
    stockUseLoss 3 1 (32 / 41 : ℝ) 1 = 11025 / 6724 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

theorem stockHoldLoss_three_one_thirtytwo_fortyfirsts_one_eq_sq :
    stockHoldLoss 3 1 (32 / 41 : ℝ) 1 = (71 / 82 : ℝ) ^ 2 := by
  rw [stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  norm_num

theorem stockUseLoss_three_one_thirtytwo_fortyfirsts_one_eq_sq :
    stockUseLoss 3 1 (32 / 41 : ℝ) 1 = (105 / 82 : ℝ) ^ 2 := by
  rw [stockUseLoss_three_one_thirtytwo_fortyfirsts_one]
  norm_num

/-- The pure hold stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_hold_three_one_thirtytwo_fortyfirsts_one :
    roundLossThrough (32 / 41 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      5041 / 6724 := by
  have h : roundLossThrough (32 / 41 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 5041 / 6724 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_use_three_one_thirtytwo_fortyfirsts_one :
    roundLossThrough (32 / 41 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      11025 / 6724 := by
  have h : roundLossThrough (32 / 41 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 11025 / 6724 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_thirtytwo_fortyfirsts_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the convex combination of the two
explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_thirtytwo_fortyfirsts_one (x : ℝ) :
    stockOwnLoss 3 1 (32 / 41 : ℝ) 1 x =
      x * roundLossThrough (32 / 41 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (32 / 41 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_thirtytwo_fortyfirsts_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (32 / 41 : ℝ) 1 x =
      x * (5041 / 6724 : ℝ) + (1 - x) * (11025 / 6724 : ℝ) := by
  rw [stockOwnLoss_three_one_thirtytwo_fortyfirsts_one,
    roundLossThrough_hold_three_one_thirtytwo_fortyfirsts_one,
    roundLossThrough_use_three_one_thirtytwo_fortyfirsts_one]

/-- A single-fraction form of the same mixed loss. -/
theorem stockOwnLoss_three_one_thirtytwo_fortyfirsts_one_affine (x : ℝ) :
    stockOwnLoss 3 1 (32 / 41 : ℝ) 1 x = (11025 - 5984 * x) / 6724 := by
  rw [stockOwnLoss_three_one_thirtytwo_fortyfirsts_one_closed]
  ring

/-- The mixed own loss at the balanced mixture `x = 1/2`. -/
theorem stockOwnLoss_three_one_thirtytwo_fortyfirsts_one_half :
    stockOwnLoss 3 1 (32 / 41 : ℝ) 1 (1 / 2) = 8033 / 6724 := by
  rw [stockOwnLoss_three_one_thirtytwo_fortyfirsts_one_affine]
  norm_num

/-- The own reference is the negative binary logarithm of the explicit
convex combination. -/
theorem stockOwnRef_three_one_thirtytwo_fortyfirsts_one (x : ℝ) :
    stockOwnRef 3 1 (32 / 41 : ℝ) 1 x =
      -Real.logb 2
        (x * (5041 / 6724 : ℝ) + (1 - x) * (11025 / 6724 : ℝ)) := by
  rw [stockOwnRef_eq_roundLossThrough_mix]
  norm_num only [div_one]
  rw [roundLossThrough_hold_three_one_thirtytwo_fortyfirsts_one,
    roundLossThrough_use_three_one_thirtytwo_fortyfirsts_one]

/-- The own reference at the balanced mixture `x = 1/2`. -/
theorem stockOwnRef_three_one_thirtytwo_fortyfirsts_one_half :
    stockOwnRef 3 1 (32 / 41 : ℝ) 1 (1 / 2) =
      -Real.logb 2 (8033 / 6724) := by
  rw [stockOwnRef_three_one_thirtytwo_fortyfirsts_one]
  norm_num

/-! ## The concrete own-reference/`Par` bridge -/

theorem stockOwnNext_three_one_thirtytwo_fortyfirsts_one_eq_parLaw (β x : ℝ) :
    stockOwnNext 3 1 (32 / 41 : ℝ) 1 β x =
      (stockOwnParAt β (stockOwnRef 3 1 (32 / 41 : ℝ) 1 x)).law
        (stockOwnChoice 3 1 (32 / 41 : ℝ) 1)
        (stockOwnRef 3 1 (32 / 41 : ℝ) 1 x) true := by
  exact stockOwnNext_eq_parLaw 3 1 (32 / 41 : ℝ) 1 β x

theorem stockOwnNext_odds_three_one_thirtytwo_fortyfirsts_one (β x : ℝ) :
    stockOwnNext 3 1 (32 / 41 : ℝ) 1 β x /
        (1 - stockOwnNext 3 1 (32 / 41 : ℝ) 1 β x) =
      Real.exp (β * stockRefGap (stockOwnRef 3 1 (32 / 41 : ℝ) 1 x)
        (stockHoldAfter 3 1 (32 / 41 : ℝ) 1) (stockUseAfter (32 / 41 : ℝ))) := by
  exact stockOwnNext_odds 3 1 (32 / 41 : ℝ) 1 β x

theorem stockOwnFixedPoint_three_one_thirtytwo_fortyfirsts_one_iff_parOwn
    {β x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnFixedPoint 3 1 (32 / 41 : ℝ) 1 β x ↔
      own (stockOwnParAt β (stockOwnRef 3 1 (32 / 41 : ℝ) 1 x))
        (stockOwnChoice 3 1 (32 / 41 : ℝ) 1)
        (stockOwnRef 3 1 (32 / 41 : ℝ) 1 x) := by
  exact stockOwnFixedPoint_iff_parOwn (by norm_num) (by norm_num) (by norm_num) β hx

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one :
    stockOwnLossRatio 3 1 (32 / 41 : ℝ) 1 = 5041 / 11025 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_thirtytwo_fortyfirsts_one,
    stockUseLoss_three_one_thirtytwo_fortyfirsts_one]
  norm_num

theorem stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one_eq_sq :
    stockOwnLossRatio 3 1 (32 / 41 : ℝ) 1 = (71 / 105 : ℝ) ^ 2 := by
  rw [stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_thirtytwo_fortyfirsts_one :
    Real.sqrt (stockHoldLoss 3 1 (32 / 41 : ℝ) 1) = 71 / 82 := by
  rw [stockHoldLoss_three_one_thirtytwo_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_thirtytwo_fortyfirsts_one :
    Real.sqrt (stockUseLoss 3 1 (32 / 41 : ℝ) 1) = 105 / 82 := by
  rw [stockUseLoss_three_one_thirtytwo_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one :
    Real.sqrt (stockOwnLossRatio 3 1 (32 / 41 : ℝ) 1) = 71 / 105 := by
  rw [stockOwnLossRatio_three_one_thirtytwo_fortyfirsts_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one :
    stockOwnFoldStrengthThreshold 3 1 (32 / 41 : ℝ) 1 =
      (88 / 17) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
    sqrt_stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_thirtytwo_fortyfirsts_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (32 / 41 : ℝ) 1 =
      (17 / 88) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
    sqrt_stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one :
    stockOwnFoldThresholdGap 3 1 (32 / 41 : ℝ) 1 =
      (7455 / 1496) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one,
    stockOwnFoldLowerStrengthThreshold_three_one_thirtytwo_fortyfirsts_one]
  ring

/-- The two explicit strengths straddle `log 2`. -/
theorem stockOwnFoldThresholds_three_one_thirtytwo_fortyfirsts_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (32 / 41 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (32 / 41 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_thirtytwo_fortyfirsts_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one]
    nlinarith

theorem stockOwnFoldThresholds_three_one_thirtytwo_fortyfirsts_one_product :
    stockOwnFoldStrengthThreshold 3 1 (32 / 41 : ℝ) 1 *
        stockOwnFoldLowerStrengthThreshold 3 1 (32 / 41 : ℝ) 1 =
      (Real.log 2) ^ 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one,
    stockOwnFoldLowerStrengthThreshold_three_one_thirtytwo_fortyfirsts_one]
  ring

/-- The threshold gap exceeds four copies of `log 2`. -/
theorem four_log_two_lt_stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one :
    4 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (32 / 41 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (4 : ℝ) < 7455 / 1496 := by norm_num
  exact mul_lt_mul_of_pos_right hcoef hlog

/-- A two-sided rational window for the threshold gap. -/
theorem stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one_window :
    4 * Real.log 2 < stockOwnFoldThresholdGap 3 1 (32 / 41 : ℝ) 1 ∧
      stockOwnFoldThresholdGap 3 1 (32 / 41 : ℝ) 1 <
        5 * Real.log 2 := by
  constructor
  · exact four_log_two_lt_stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one
  · rw [stockOwnFoldThresholdGap_three_one_thirtytwo_fortyfirsts_one]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcoef : (7455 / 1496 : ℝ) < 5 := by norm_num
    exact mul_lt_mul_of_pos_right hcoef hlog

/-! ## Discriminant factorisation and double-root quadratics -/

theorem stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (32 / 41 : ℝ) 1 β =
      (1496 / 1681 : ℝ) ^ 2 *
        (β - (88 / 17) * Real.log 2) *
          (β - (17 / 88) * Real.log 2) := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
    stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_upper :
    stockOwnFoldDiscriminant 3 1 (32 / 41 : ℝ) 1
      ((88 / 17) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_lower :
    stockOwnFoldDiscriminant 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_log_two :
    stockOwnFoldDiscriminant 3 1 (32 / 41 : ℝ) 1 (Real.log 2) =
      -(7541336 / 2825761 : ℝ) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (32 / 41 : ℝ) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (7541336 / 2825761 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  linarith

theorem stockOwnFoldQuad_three_one_thirtytwo_fortyfirsts_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (32 / 41 : ℝ) 1 ((88 / 17) * Real.log 2) x =
      (Real.log 2 / 6724) * (176 * x - 105) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
    stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  ring

theorem stockOwnFoldQuad_three_one_thirtytwo_fortyfirsts_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (32 / 41 : ℝ) 1 ((17 / 88) * Real.log 2) x =
      (Real.log 2 / 6724) * (34 * x - 105) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
    stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
  ring

/-- At the upper threshold both explicit derivative roots coalesce at
`105 / 176`. -/
theorem stockOwnFold_roots_three_one_thirtytwo_fortyfirsts_one_upper :
    stockOwnFoldUpperRoot 3 1 (32 / 41 : ℝ) 1
        ((88 / 17) * Real.log 2) = 105 / 176 ∧
      stockOwnFoldLowerRoot 3 1 (32 / 41 : ℝ) 1
        ((88 / 17) * Real.log 2) = 105 / 176 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_upper,
      stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
      stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_upper,
      stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
      stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
    field_simp [hlog]
    ring

/-- At the lower threshold both explicit derivative roots coalesce at
`105 / 34`. -/
theorem stockOwnFold_roots_three_one_thirtytwo_fortyfirsts_one_lower :
    stockOwnFoldUpperRoot 3 1 (32 / 41 : ℝ) 1
        ((17 / 88) * Real.log 2) = 105 / 34 ∧
      stockOwnFoldLowerRoot 3 1 (32 / 41 : ℝ) 1
        ((17 / 88) * Real.log 2) = 105 / 34 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_lower,
      stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
      stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_thirtytwo_fortyfirsts_one_lower,
      stockUseLoss_three_one_thirtytwo_fortyfirsts_one,
      stockHoldLoss_three_one_thirtytwo_fortyfirsts_one]
    field_simp [hlog]
    ring

/-! ## Exact location of any candidate middle fold at either threshold -/

/-- Any middle fold at the upper threshold must sit at the coalesced derivative
root `105 / 176`. -/
theorem stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_upper_eq
    {x : ℝ}
    (hx : stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1
      ((88 / 17) * Real.log 2) x) :
    x = 105 / 176 := by
  have hfp : stockOwnFixedPoint 3 1 (32 / 41 : ℝ) 1
      ((88 / 17) * Real.log 2) x := hx.1.1
  have hq : stockOwnFoldQuad 3 1 (32 / 41 : ℝ) 1
      ((88 / 17) * Real.log 2) x = 0 :=
    ((stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).1 hx).2
  rw [stockOwnFoldQuad_three_one_thirtytwo_fortyfirsts_one_upper] at hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (Real.log 2 / 6724 : ℝ) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hq with hzero | hsq
  · exact absurd hzero hcoef
  · have hlin : 176 * x - 105 = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith

/-- At the upper threshold a middle fold is equivalent to the coalesced
derivative root `105 / 176` being a middle fixed point. -/
theorem stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_upper_iff
    {x : ℝ} :
    stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1
        ((88 / 17) * Real.log 2) x ↔
      x = 105 / 176 ∧
        stockOwnMiddleFixedPoint 3 1 (32 / 41 : ℝ) 1
          ((88 / 17) * Real.log 2) x := by
  constructor
  · intro hx
    exact ⟨stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_upper_eq hx, hx.1⟩
  · rintro ⟨hxeq, hm⟩
    subst hxeq
    have hfp : stockOwnFixedPoint 3 1 (32 / 41 : ℝ) 1
        ((88 / 17) * Real.log 2) (105 / 176) := hm.1
    have hq : stockOwnFoldQuad 3 1 (32 / 41 : ℝ) 1
        ((88 / 17) * Real.log 2) (105 / 176) = 0 := by
      rw [stockOwnFoldQuad_three_one_thirtytwo_fortyfirsts_one_upper]
      norm_num
    exact (stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).2
      ⟨hm, hq⟩

/-- Any middle fold at the lower threshold must sit at the coalesced derivative
root `105 / 34`, which lies outside the unit interval. -/
theorem stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_lower_eq
    {x : ℝ}
    (hx : stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) x) :
    x = 105 / 34 := by
  have hfp : stockOwnFixedPoint 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) x := hx.1.1
  have hq : stockOwnFoldQuad 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) x = 0 :=
    ((stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).1 hx).2
  rw [stockOwnFoldQuad_three_one_thirtytwo_fortyfirsts_one_lower] at hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (Real.log 2 / 6724 : ℝ) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hq with hzero | hsq
  · exact absurd hzero hcoef
  · have hlin : 34 * x - 105 = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith

/-- Direct non-existence of a middle fold at the lower threshold, because its
unique candidate `105 / 34` violates the fixed-point bounds. -/
theorem not_exists_stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_at_lower_direct :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) x := by
  rintro ⟨x, hx⟩
  have hloc := stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_lower_eq hx
  have hb := stockOwnFixedPoint_bounds hx.1.1
  linarith

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_of_lt
    {β : ℝ} (hβ : β < (88 / 17) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_thirtytwo_fortyfirsts_one]

/-- At the lower threshold there is no middle fold either. -/
theorem not_exists_stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_at_lower :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (32 / 41 : ℝ) 1
      ((17 / 88) * Real.log 2) x := by
  apply not_exists_stockOwnMiddleFold_three_one_thirtytwo_fortyfirsts_one_of_lt
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end SafeAgents.StockChain.OwnFixedPoint.ThirtyTwoFortyFirstsBridge

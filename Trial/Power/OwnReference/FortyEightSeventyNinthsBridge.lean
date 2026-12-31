import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / plan / fold / `Par` bridge at `48/79`

On the slice `(γh, ζ, γr, η) = (3, 1, 48/79, 1)`, the conic
`2 r^2 + r + 1` is the rational square `(121/79)^2`.  The first four
unit-rate wait weights and both pure stock losses are therefore explicit;
the latter are rational squares `(121/158)^2` and `(175/158)^2` and are also
the terminal-inclusive losses of the two pure three-date round profiles.
We specialise the own-reference/`Par` bridge and compute the mixed loss,
loss ratio, square roots, fold thresholds, discriminant factorisation,
double-root quadratics and the middle-fold location data in closed form.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FortyEightSeventyNinthsBridge

open Finset SafeAgents SafeAgents.Constrained SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## Wait-weight coordinates at `γr = 48/79` -/

theorem waitWeight_fortyeight_seventyninths_one :
    waitWeight 1 (48 / 79 : ℝ) 1 = 127 / 79 := by
  rw [waitWeight_unit_left_one]
  norm_num

theorem waitWeight_fortyeight_seventyninths_two :
    waitWeight 1 (48 / 79 : ℝ) 2 = 12337 / 6241 := by
  rw [waitWeight_unit_left_two]
  norm_num [pow_two]

theorem waitWeight_fortyeight_seventyninths_three :
    waitWeight 1 (48 / 79 : ℝ) 3 = 1085215 / 493039 := by
  norm_num [waitWeight, Finset.sum_range_succ]

theorem waitWeight_fortyeight_seventyninths_four :
    waitWeight 1 (48 / 79 : ℝ) 4 = 91040401 / 38950081 := by
  norm_num [waitWeight, Finset.sum_range_succ]

/-! ## The conic-square certificate and pure stock losses -/

/-- The conic `2 r^2 + r + 1` is a rational square at `r = 48/79`. -/
theorem two_mul_sq_add_add_one_fortyeight_seventyninths :
    2 * (48 / 79 : ℝ) ^ 2 + 48 / 79 + 1 = (121 / 79) ^ 2 := by
  norm_num

theorem stockHoldLoss_three_one_fortyeight_seventyninths_one :
    stockHoldLoss 3 1 (48 / 79 : ℝ) 1 = 14641 / 24964 := by
  rw [stockHoldLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_one,
    waitWeight_unit_left_two, pow_two]

theorem stockUseLoss_three_one_fortyeight_seventyninths_one :
    stockUseLoss 3 1 (48 / 79 : ℝ) 1 = 30625 / 24964 := by
  rw [stockUseLoss_eq_waitWeight_coordinates]
  norm_num [stockStartCount, Real.rpow_neg_one, waitWeight_unit_left_two,
    pow_two]

theorem stockHoldLoss_three_one_fortyeight_seventyninths_one_eq_sq :
    stockHoldLoss 3 1 (48 / 79 : ℝ) 1 = (121 / 158 : ℝ) ^ 2 := by
  rw [stockHoldLoss_three_one_fortyeight_seventyninths_one]
  norm_num

theorem stockUseLoss_three_one_fortyeight_seventyninths_one_eq_sq :
    stockUseLoss 3 1 (48 / 79 : ℝ) 1 = (175 / 158 : ℝ) ^ 2 := by
  rw [stockUseLoss_three_one_fortyeight_seventyninths_one]
  norm_num

/-- The pure hold stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_hold_three_one_fortyeight_seventyninths_one :
    roundLossThrough (48 / 79 : ℝ) 1 2 (stockChainHoldProfile 3 1) =
      14641 / 24964 := by
  have h : roundLossThrough (48 / 79 : ℝ) (1 / 1) 2
      (stockChainHoldProfile 3 1) = 14641 / 24964 := by
    rw [roundLossThrough_stockChainHoldProfile,
      ← stockHoldLoss_eq_ownStartHoldLoss,
      stockHoldLoss_three_one_fortyeight_seventyninths_one]
  norm_num only [div_one] at h
  exact h

/-- The pure use stock loss is the terminal-inclusive loss of its pure
three-date two-rates profile at this tuple. -/
theorem roundLossThrough_use_three_one_fortyeight_seventyninths_one :
    roundLossThrough (48 / 79 : ℝ) 1 2 (stockChainUseProfile 3 1) =
      30625 / 24964 := by
  have h : roundLossThrough (48 / 79 : ℝ) (1 / 1) 2
      (stockChainUseProfile 3 1) = 30625 / 24964 := by
    rw [roundLossThrough_stockChainUseProfile,
      ← stockUseLoss_eq_ownStartUseLoss,
      stockUseLoss_three_one_fortyeight_seventyninths_one]
  norm_num only [div_one] at h
  exact h

/-- The mixed own-reference loss is the convex combination of the two
explicit terminal-inclusive round losses. -/
theorem stockOwnLoss_three_one_fortyeight_seventyninths_one (x : ℝ) :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 x =
      x * roundLossThrough (48 / 79 : ℝ) 1 2 (stockChainHoldProfile 3 1) +
        (1 - x) * roundLossThrough (48 / 79 : ℝ) 1 2
          (stockChainUseProfile 3 1) := by
  rw [stockOwnLoss_eq_roundLossThrough_mix]
  norm_num

theorem stockOwnLoss_three_one_fortyeight_seventyninths_one_closed (x : ℝ) :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 x =
      x * (14641 / 24964 : ℝ) + (1 - x) * (30625 / 24964 : ℝ) := by
  rw [stockOwnLoss_three_one_fortyeight_seventyninths_one,
    roundLossThrough_hold_three_one_fortyeight_seventyninths_one,
    roundLossThrough_use_three_one_fortyeight_seventyninths_one]

/-- A single-fraction form of the same mixed loss. -/
theorem stockOwnLoss_three_one_fortyeight_seventyninths_one_affine (x : ℝ) :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 x = (30625 - 15984 * x) / 24964 := by
  rw [stockOwnLoss_three_one_fortyeight_seventyninths_one_closed]
  ring

theorem stockOwnLoss_three_one_fortyeight_seventyninths_one_zero :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 0 = 30625 / 24964 := by
  rw [stockOwnLoss_three_one_fortyeight_seventyninths_one_affine]
  norm_num

theorem stockOwnLoss_three_one_fortyeight_seventyninths_one_one :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 1 = 14641 / 24964 := by
  rw [stockOwnLoss_three_one_fortyeight_seventyninths_one_affine]
  norm_num

/-- The mixed own loss at the balanced mixture `x = 1/2`. -/
theorem stockOwnLoss_three_one_fortyeight_seventyninths_one_half :
    stockOwnLoss 3 1 (48 / 79 : ℝ) 1 (1 / 2) = 22633 / 24964 := by
  rw [stockOwnLoss_three_one_fortyeight_seventyninths_one_affine]
  norm_num

/-- The own reference is the negative binary logarithm of the explicit
convex combination. -/
theorem stockOwnRef_three_one_fortyeight_seventyninths_one (x : ℝ) :
    stockOwnRef 3 1 (48 / 79 : ℝ) 1 x =
      -Real.logb 2
        (x * (14641 / 24964 : ℝ) + (1 - x) * (30625 / 24964 : ℝ)) := by
  rw [stockOwnRef_eq_roundLossThrough_mix]
  norm_num only [div_one]
  rw [roundLossThrough_hold_three_one_fortyeight_seventyninths_one,
    roundLossThrough_use_three_one_fortyeight_seventyninths_one]

/-- The own reference at the balanced mixture `x = 1/2`. -/
theorem stockOwnRef_three_one_fortyeight_seventyninths_one_half :
    stockOwnRef 3 1 (48 / 79 : ℝ) 1 (1 / 2) =
      -Real.logb 2 (22633 / 24964) := by
  rw [stockOwnRef_three_one_fortyeight_seventyninths_one]
  norm_num

/-! ## The concrete own-reference/`Par` bridge -/

theorem stockOwnNext_three_one_fortyeight_seventyninths_one_eq_parLaw (β x : ℝ) :
    stockOwnNext 3 1 (48 / 79 : ℝ) 1 β x =
      (stockOwnParAt β (stockOwnRef 3 1 (48 / 79 : ℝ) 1 x)).law
        (stockOwnChoice 3 1 (48 / 79 : ℝ) 1)
        (stockOwnRef 3 1 (48 / 79 : ℝ) 1 x) true := by
  exact stockOwnNext_eq_parLaw 3 1 (48 / 79 : ℝ) 1 β x

theorem stockOwnNext_odds_three_one_fortyeight_seventyninths_one (β x : ℝ) :
    stockOwnNext 3 1 (48 / 79 : ℝ) 1 β x /
        (1 - stockOwnNext 3 1 (48 / 79 : ℝ) 1 β x) =
      Real.exp (β * stockRefGap (stockOwnRef 3 1 (48 / 79 : ℝ) 1 x)
        (stockHoldAfter 3 1 (48 / 79 : ℝ) 1) (stockUseAfter (48 / 79 : ℝ))) := by
  exact stockOwnNext_odds 3 1 (48 / 79 : ℝ) 1 β x

theorem stockOwnFixedPoint_three_one_fortyeight_seventyninths_one_iff_parOwn
    {β x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    stockOwnFixedPoint 3 1 (48 / 79 : ℝ) 1 β x ↔
      own (stockOwnParAt β (stockOwnRef 3 1 (48 / 79 : ℝ) 1 x))
        (stockOwnChoice 3 1 (48 / 79 : ℝ) 1)
        (stockOwnRef 3 1 (48 / 79 : ℝ) 1 x) := by
  exact stockOwnFixedPoint_iff_parOwn (by norm_num) (by norm_num) (by norm_num) β hx

/-! ## Rational square roots and exact fold thresholds -/

theorem stockOwnLossRatio_three_one_fortyeight_seventyninths_one :
    stockOwnLossRatio 3 1 (48 / 79 : ℝ) 1 = 14641 / 30625 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_fortyeight_seventyninths_one,
    stockUseLoss_three_one_fortyeight_seventyninths_one]
  norm_num

theorem sqrt_stockHoldLoss_three_one_fortyeight_seventyninths_one :
    Real.sqrt (stockHoldLoss 3 1 (48 / 79 : ℝ) 1) = 121 / 158 := by
  rw [stockHoldLoss_three_one_fortyeight_seventyninths_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_stockUseLoss_three_one_fortyeight_seventyninths_one :
    Real.sqrt (stockUseLoss 3 1 (48 / 79 : ℝ) 1) = 175 / 158 := by
  rw [stockUseLoss_three_one_fortyeight_seventyninths_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnLossRatio_three_one_fortyeight_seventyninths_one_eq_sq :
    stockOwnLossRatio 3 1 (48 / 79 : ℝ) 1 = (121 / 175 : ℝ) ^ 2 := by
  rw [stockOwnLossRatio_three_one_fortyeight_seventyninths_one]
  norm_num

theorem sqrt_stockOwnLossRatio_three_one_fortyeight_seventyninths_one :
    Real.sqrt (stockOwnLossRatio 3 1 (48 / 79 : ℝ) 1) = 121 / 175 := by
  rw [stockOwnLossRatio_three_one_fortyeight_seventyninths_one_eq_sq]
  exact Real.sqrt_sq (by norm_num)

theorem stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one :
    stockOwnFoldStrengthThreshold 3 1 (48 / 79 : ℝ) 1 =
      (148 / 27) * Real.log 2 := by
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fortyeight_seventyninths_one,
    sqrt_stockHoldLoss_three_one_fortyeight_seventyninths_one]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_fortyeight_seventyninths_one :
    stockOwnFoldLowerStrengthThreshold 3 1 (48 / 79 : ℝ) 1 =
      (27 / 148) * Real.log 2 := by
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_fortyeight_seventyninths_one,
    sqrt_stockHoldLoss_three_one_fortyeight_seventyninths_one]
  ring

theorem stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one :
    stockOwnFoldThresholdGap 3 1 (48 / 79 : ℝ) 1 =
      (21175 / 3996) * Real.log 2 := by
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_fortyeight_seventyninths_one]
  ring

/-- The two explicit strengths straddle `log 2`. -/
theorem stockOwnFoldThresholds_three_one_fortyeight_seventyninths_one_separated :
    stockOwnFoldLowerStrengthThreshold 3 1 (48 / 79 : ℝ) 1 < Real.log 2 ∧
      Real.log 2 < stockOwnFoldStrengthThreshold 3 1 (48 / 79 : ℝ) 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [stockOwnFoldLowerStrengthThreshold_three_one_fortyeight_seventyninths_one]
    nlinarith
  · rw [stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one]
    nlinarith

theorem stockOwnFoldThresholds_three_one_fortyeight_seventyninths_one_product :
    stockOwnFoldStrengthThreshold 3 1 (48 / 79 : ℝ) 1 *
        stockOwnFoldLowerStrengthThreshold 3 1 (48 / 79 : ℝ) 1 =
      (Real.log 2) ^ 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one,
    stockOwnFoldLowerStrengthThreshold_three_one_fortyeight_seventyninths_one]
  ring

/-- The threshold gap exceeds five copies of `log 2`. -/
theorem five_log_two_lt_stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one :
    5 * Real.log 2 <
      stockOwnFoldThresholdGap 3 1 (48 / 79 : ℝ) 1 := by
  rw [stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (5 : ℝ) < 21175 / 3996 := by norm_num
  exact mul_lt_mul_of_pos_right hcoef hlog

/-- The threshold gap is strictly below six copies of `log 2`. -/
theorem stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one_lt_six_log_two :
    stockOwnFoldThresholdGap 3 1 (48 / 79 : ℝ) 1 <
      6 * Real.log 2 := by
  rw [stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (21175 / 3996 : ℝ) < 6 := by norm_num
  exact mul_lt_mul_of_pos_right hcoef hlog

/-- A two-sided rational window for the threshold gap. -/
theorem stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one_window :
    5 * Real.log 2 <
        stockOwnFoldThresholdGap 3 1 (48 / 79 : ℝ) 1 ∧
      stockOwnFoldThresholdGap 3 1 (48 / 79 : ℝ) 1 <
        6 * Real.log 2 :=
  ⟨five_log_two_lt_stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one,
    stockOwnFoldThresholdGap_three_one_fortyeight_seventyninths_one_lt_six_log_two⟩

/-! ## Discriminant factorisation and double-root quadratics -/

theorem stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_factor
    (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (48 / 79 : ℝ) 1 β =
      (3996 / 6241 : ℝ) ^ 2 *
        (β - (148 / 27) * Real.log 2) *
          (β - (27 / 148) * Real.log 2) := by
  unfold stockOwnFoldDiscriminant
  rw [stockUseLoss_three_one_fortyeight_seventyninths_one,
    stockHoldLoss_three_one_fortyeight_seventyninths_one]
  ring

theorem stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_upper :
    stockOwnFoldDiscriminant 3 1 (48 / 79 : ℝ) 1
      ((148 / 27) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_lower :
    stockOwnFoldDiscriminant 3 1 (48 / 79 : ℝ) 1
      ((27 / 148) * Real.log 2) = 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_log_two :
    stockOwnFoldDiscriminant 3 1 (48 / 79 : ℝ) 1 (Real.log 2) =
      -(58505436 / 38950081 : ℝ) * (Real.log 2) ^ 2 := by
  rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_factor]
  ring

theorem stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_log_two_neg :
    stockOwnFoldDiscriminant 3 1 (48 / 79 : ℝ) 1 (Real.log 2) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (58505436 / 38950081 : ℝ) * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  linarith

theorem stockOwnFoldQuad_three_one_fortyeight_seventyninths_one_upper (x : ℝ) :
    stockOwnFoldQuad 3 1 (48 / 79 : ℝ) 1 ((148 / 27) * Real.log 2) x =
      (Real.log 2 / 24964) * (296 * x - 175) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_fortyeight_seventyninths_one,
    stockHoldLoss_three_one_fortyeight_seventyninths_one]
  ring

theorem stockOwnFoldQuad_three_one_fortyeight_seventyninths_one_lower (x : ℝ) :
    stockOwnFoldQuad 3 1 (48 / 79 : ℝ) 1 ((27 / 148) * Real.log 2) x =
      (Real.log 2 / 24964) * (54 * x - 175) ^ 2 := by
  unfold stockOwnFoldQuad
  rw [stockUseLoss_three_one_fortyeight_seventyninths_one,
    stockHoldLoss_three_one_fortyeight_seventyninths_one]
  ring

/-- At the upper threshold both explicit derivative roots coalesce at
`175 / 296`. -/
theorem stockOwnFold_roots_three_one_fortyeight_seventyninths_one_upper :
    stockOwnFoldUpperRoot 3 1 (48 / 79 : ℝ) 1
        ((148 / 27) * Real.log 2) = 175 / 296 ∧
      stockOwnFoldLowerRoot 3 1 (48 / 79 : ℝ) 1
        ((148 / 27) * Real.log 2) = 175 / 296 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_upper,
      stockUseLoss_three_one_fortyeight_seventyninths_one,
      stockHoldLoss_three_one_fortyeight_seventyninths_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_upper,
      stockUseLoss_three_one_fortyeight_seventyninths_one,
      stockHoldLoss_three_one_fortyeight_seventyninths_one]
    field_simp [hlog]
    ring

/-- At the lower threshold both explicit derivative roots coalesce at
`175 / 54`. -/
theorem stockOwnFold_roots_three_one_fortyeight_seventyninths_one_lower :
    stockOwnFoldUpperRoot 3 1 (48 / 79 : ℝ) 1
        ((27 / 148) * Real.log 2) = 175 / 54 ∧
      stockOwnFoldLowerRoot 3 1 (48 / 79 : ℝ) 1
        ((27 / 148) * Real.log 2) = 175 / 54 := by
  have hlog : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  constructor
  · unfold stockOwnFoldUpperRoot
    rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_lower,
      stockUseLoss_three_one_fortyeight_seventyninths_one,
      stockHoldLoss_three_one_fortyeight_seventyninths_one]
    field_simp [hlog]
    ring
  · unfold stockOwnFoldLowerRoot
    rw [stockOwnFoldDiscriminant_three_one_fortyeight_seventyninths_one_lower,
      stockUseLoss_three_one_fortyeight_seventyninths_one,
      stockHoldLoss_three_one_fortyeight_seventyninths_one]
    field_simp [hlog]
    ring

/-! ## Exact location of any candidate middle fold at either threshold -/

/-- Any middle fold at the upper threshold must sit at the coalesced derivative
root `175 / 296`. -/
theorem stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_upper_eq
    {x : ℝ}
    (hx : stockOwnMiddleFold 3 1 (48 / 79 : ℝ) 1
      ((148 / 27) * Real.log 2) x) :
    x = 175 / 296 := by
  have hfp : stockOwnFixedPoint 3 1 (48 / 79 : ℝ) 1
      ((148 / 27) * Real.log 2) x := hx.1.1
  have hq : stockOwnFoldQuad 3 1 (48 / 79 : ℝ) 1
      ((148 / 27) * Real.log 2) x = 0 :=
    ((stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).1 hx).2
  rw [stockOwnFoldQuad_three_one_fortyeight_seventyninths_one_upper] at hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (Real.log 2 / 24964 : ℝ) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hq with hzero | hsq
  · exact absurd hzero hcoef
  · have hlin : 296 * x - 175 = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith

/-- At the upper threshold a middle fold is equivalent to the coalesced
derivative root `175 / 296` being a middle fixed point. -/
theorem stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_upper_iff
    {x : ℝ} :
    stockOwnMiddleFold 3 1 (48 / 79 : ℝ) 1
        ((148 / 27) * Real.log 2) x ↔
      x = 175 / 296 ∧
        stockOwnMiddleFixedPoint 3 1 (48 / 79 : ℝ) 1
          ((148 / 27) * Real.log 2) x := by
  constructor
  · intro hx
    exact ⟨stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_upper_eq hx,
      hx.1⟩
  · rintro ⟨hxeq, hm⟩
    subst hxeq
    have hfp : stockOwnFixedPoint 3 1 (48 / 79 : ℝ) 1
        ((148 / 27) * Real.log 2) (175 / 296) := hm.1
    have hq : stockOwnFoldQuad 3 1 (48 / 79 : ℝ) 1
        ((148 / 27) * Real.log 2) (175 / 296) = 0 := by
      rw [stockOwnFoldQuad_three_one_fortyeight_seventyninths_one_upper]
      norm_num
    exact (stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).2
      ⟨hm, hq⟩

/-- Any middle fold at the lower threshold must sit at the coalesced derivative
root `175 / 54`, which lies outside the unit interval. -/
theorem stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_lower_eq
    {x : ℝ}
    (hx : stockOwnMiddleFold 3 1 (48 / 79 : ℝ) 1
      ((27 / 148) * Real.log 2) x) :
    x = 175 / 54 := by
  have hfp : stockOwnFixedPoint 3 1 (48 / 79 : ℝ) 1
      ((27 / 148) * Real.log 2) x := hx.1.1
  have hq : stockOwnFoldQuad 3 1 (48 / 79 : ℝ) 1
      ((27 / 148) * Real.log 2) x = 0 :=
    ((stockOwnMiddleFold_iff_quad (by norm_num) (by norm_num) hfp).1 hx).2
  rw [stockOwnFoldQuad_three_one_fortyeight_seventyninths_one_lower] at hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : (Real.log 2 / 24964 : ℝ) ≠ 0 := by positivity
  rcases mul_eq_zero.mp hq with hzero | hsq
  · exact absurd hzero hcoef
  · have hlin : 54 * x - 175 = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith

/-- Below the explicit upper strength this concrete slice has no middle fold. -/
theorem not_exists_stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_of_lt
    {β : ℝ} (hβ : β < (148 / 27) * Real.log 2) :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (48 / 79 : ℝ) 1 β x := by
  apply not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num)
  rwa [stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one]

/-- At the lower threshold there is no middle fold either, since it lies
strictly below the upper threshold. -/
theorem not_exists_stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_at_lower :
    ¬ ∃ x, stockOwnMiddleFold 3 1 (48 / 79 : ℝ) 1
      ((27 / 148) * Real.log 2) x := by
  apply not_exists_stockOwnMiddleFold_three_one_fortyeight_seventyninths_one_of_lt
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Below the explicit upper strength, and for nonnegative strength, the
own-reference fixed point is unique on this concrete slice. -/
theorem existsUnique_stockOwnFixedPoint_three_one_fortyeight_seventyninths_one_of_lt
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < (148 / 27) * Real.log 2) :
    ∃! x, stockOwnFixedPoint 3 1 (48 / 79 : ℝ) 1 β x := by
  apply existsUnique_stockOwnFixedPoint_of_lt_strengthThreshold
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ0
  rwa [stockOwnFoldStrengthThreshold_three_one_fortyeight_seventyninths_one]

end SafeAgents.StockChain.OwnFixedPoint.FortyEightSeventyNinthsBridge

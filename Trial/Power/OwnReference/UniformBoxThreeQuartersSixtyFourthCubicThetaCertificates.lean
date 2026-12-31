import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# Explicit certificates on a three-quarters, sixty-fourth, cubic-theta uniform box

This file works out the fresh box `B = 1`, `ρ = 1/64`, `Θ = 3` and its
boundary member `(γh, ζ, γr, η, β) = (3/4, 2, 1/64, 6, 1)`.  All three
scalar endpoints `β = B`, `γr = ρ` and `η / ζ = Θ` are attained.  The exact
losses and contraction constants are rational apart from the common factor
`log 2`; the resulting pointwise window also gives a sharpness witness against
a uniform bound `1/64` on the whole box.

The box is genuinely fresh: the angle `γh = 3/4`, the count exponent `ζ = 2`,
the stock rate `γr = 1/64` and the discount cap `Θ = 3` are combined in a way
not covered by the merged log-2, quadratic-theta, cubic-theta, quartic-theta
and two-thirds certificates.  In addition to the pointwise and uniform
certificates we record the exact ratio of the simultaneous-endpoint constant
to the uniform factor, an explicit two-sided witness window showing that this
ratio lies between `1/3` and `2/5`, and elementary monotonicity laws for
`UniformContractionBox` and `uniformBoxContractionFactor`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open scoped Topology NNReal

/-- The common start count at the fresh rational tuple. -/
theorem stockStartCount_threeQuartersSixtyFourthTuple :
    stockStartCount (3 / 4 : ℝ) 2 = 25 / 16 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The hold-tail loss at the fresh rational tuple. -/
theorem stockHoldTailLoss_threeQuartersSixtyFourthTuple :
    stockHoldTailLoss (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 = 2112777 / 8000000 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (3/4, 2, 1/64, 6)`. -/
theorem stockHoldLoss_threeQuartersSixtyFourthTuple :
    stockHoldLoss (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 = 27266101 / 102400000 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at `(γh, ζ, γr, η) = (3/4, 2, 1/64, 6)`. -/
theorem stockUseLoss_threeQuartersSixtyFourthTuple :
    stockUseLoss (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 = 17792841 / 64000000 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple (β : ℝ) :
    stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 β =
      6012223 * β / (545322020 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_threeQuartersSixtyFourthTuple,
    stockUseLoss_threeQuartersSixtyFourthTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh boundary tuple belongs to the box `B = 1`, `ρ = 1/64`, `Θ = 3`. -/
theorem threeQuartersSixtyFourthTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 64 : ℝ) 3
      (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box has the exact closed form
`1 / (32 * log 2)`. -/
theorem uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 = 1 / (32 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hnum : (1 : ℝ) * (1 / 64 : ℝ) * (2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by
    norm_num [Real.rpow_natCast]
  rw [hnum]
  field_simp [hlog]
  ring

/-- On the whole fresh box the uniform contraction factor is below `1/22`. -/
theorem uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 < 1 / 22 := by
  rw [uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox]
  have hlog : (11 / 16 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 32 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  rw [div_lt_iff₀ hden]
  norm_num
  linarith

/-- The fresh box factor lies strictly between `1/23` and `1/22`. -/
theorem uniformBoxContractionFactor_threeQuartersSixtyFourthBox_window :
    (1 / 23 : ℝ) < uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ∧
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 < 1 / 22 := by
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hden : 0 < 32 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  refine ⟨?_, uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond⟩
  rw [uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox,
    lt_div_iff₀ hden]
  norm_num
  linarith

/-- At unit strength the exact pointwise contraction constant lies strictly
between `1/64` and `1/62`. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple_unit_window :
    1 / 64 < stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 ∧
      stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 < 1 / 62 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple]
  simp only [mul_one]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hden : 0 < 545322020 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- At half strength the pointwise contraction constant lies strictly between
`1/128` and `1/125`. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple_half_window :
    1 / 128 < stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 (1 / 2) ∧
      stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 (1 / 2) < 1 / 125 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hden : 0 < 1090644040 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hrewrite :
      (6012223 * (1 / 2) : ℝ) / (545322020 * Real.log 2) =
        6012223 / (1090644040 * Real.log 2) := by
    field_simp [hlog]
    ring
  rw [hrewrite]
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- At strength `β = 64` the pointwise contraction constant exceeds one. -/
theorem threeQuartersSixtyFourthTuple_contraction_gt_one_at_sixtyfour :
    1 < stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 64 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpos : 0 < 545322020 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  rw [lt_div_iff₀ hpos]
  norm_num
  nlinarith

/-- Consequently strict contraction fails at the explicit rational strength
`β = 64`. -/
theorem threeQuartersSixtyFourthTuple_not_contraction_at_sixtyfour :
    ¬ stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 64 < 1 := by
  linarith [threeQuartersSixtyFourthTuple_contraction_gt_one_at_sixtyfour]

/-- Every member of the fresh box has pointwise contraction constant strictly
below `1/22`. -/
theorem threeQuartersSixtyFourthBox_stockOwnContractionConstant_lt_twentysecond
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 22 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond

/-- **Sharpness witness.** No constant at most `1/64` bounds the pointwise
contraction constant uniformly on this box: the boundary member violates it. -/
theorem not_threeQuartersSixtyFourthBox_uniform_bound_sixtyfourth :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 64 := by
  intro hbound
  have h := hbound (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1
    threeQuartersSixtyFourthTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_threeQuartersSixtyFourthTuple_unit_window.1]

/-- Strict contraction at the fresh tuple has the exact linear strength
threshold `β < 545322020 * log 2 / 6012223`. -/
theorem threeQuartersSixtyFourthTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 β < 1 ↔
      β < 545322020 * Real.log 2 / 6012223 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 545322020 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6012223)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`48097784/136330505` times the uniform box factor. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple_ratio :
    stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 =
      (48097784 / 136330505) * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple,
    uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox]
  simp only [mul_one]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The simultaneous-endpoint ratio lies strictly between `1/3` and `2/5`. -/
theorem threeQuartersSixtyFourthTuple_ratio_window :
    (1 / 3 : ℝ) < 48097784 / 136330505 ∧
      (48097784 / 136330505 : ℝ) < 2 / 5 := by
  norm_num

/-- Consequently, at simultaneous endpoints the pointwise contraction
constant lies strictly between `1/3` and `2/5` of the uniform box factor. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple_ratio_bounds :
    (1 / 3 : ℝ) * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 <
        stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 ∧
      stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 <
        (2 / 5 : ℝ) * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple_ratio]
  have hqpos : 0 < uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 := by
    rw [uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hw := threeQuartersSixtyFourthTuple_ratio_window
  constructor
  · nlinarith
  · nlinarith

/-- The exact gap between the uniform factor and the simultaneous-endpoint
pointwise constant. -/
theorem uniformBoxContractionFactor_sub_threeQuartersSixtyFourthTuple :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 -
        stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 =
      88232721 / (4362576160 * Real.log 2) := by
  rw [stockOwnContractionConstant_threeQuartersSixtyFourthTuple,
    uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox]
  simp only [mul_one]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all three endpoints attained simultaneously, the pointwise
constant is strictly below the uniform factor. -/
theorem stockOwnContractionConstant_threeQuartersSixtyFourthTuple_lt_uniformBox :
    stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 <
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 := by
  have hgap := uniformBoxContractionFactor_sub_threeQuartersSixtyFourthTuple
  have hpos : 0 < 88232721 / (4362576160 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem threeQuartersSixtyFourthTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    threeQuartersSixtyFourthTuple_mem_uniformBox
    (uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.trans
      (by norm_num))

/-- Five steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial
point. -/
theorem dist_stockOwnIterFrom_threeQuartersSixtyFourthBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow22 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 ≤
      (1 / 22 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow22) (by norm_num))

/-- The observable consecutive residual is below one millionth from step five
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_threeQuartersSixtyFourthBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow22 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 ≤
      (1 / 22 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow22) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step five on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_threeQuartersSixtyFourthBox_lt_millionth_of_five_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β) (hn : 5 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le.trans
      (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.trans
      (by norm_num)) n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow22 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 ^ 5 ≤
      (1 / 22 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_threeQuartersSixtyFourthBox_lt_twentysecond.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow22) (by norm_num))

/-- At the fresh boundary tuple itself, every unit-interval orbit has the
explicit pointwise geometric majorant `(1/62)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_threeQuartersSixtyFourthTuple_unit_le_sixtytwoth_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 p) (n : ℕ) :
    dist (stockOwnIterFrom (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 x₀ n) p ≤
      (1 / 62 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (3 / 4 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 64 : ℝ)) (η := (6 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_threeQuartersSixtyFourthTuple_unit_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step four on. -/
theorem dist_stockOwnIterFrom_threeQuartersSixtyFourthTuple_lt_millionth_of_four_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 p) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom (3 / 4 : ℝ) 2 (1 / 64 : ℝ) 6 1 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_threeQuartersSixtyFourthTuple_unit_le_sixtytwoth_pow
      hx₀ hfix n
  have hpow : (1 / 62 : ℝ) ^ n ≤ (1 / 62 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

/-- Enlarging the discount cap preserves membership in a uniform contraction
box. -/
theorem uniformContractionBox_mono_theta {B ρ Θ Θ' γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) (hΘ : Θ ≤ Θ') :
    UniformContractionBox B ρ Θ' γh ζ γr η β :=
  ⟨hbox.hγh_pos, hbox.hγh_le_one, hbox.hζ_pos, hbox.hθ_pos,
    hbox.hθ_le.trans hΘ, hbox.hγr_nonneg, hbox.hγr_le, hbox.hβ_nonneg, hbox.hβ_le⟩

/-- Enlarging the strength cap preserves membership in a uniform contraction
box. -/
theorem uniformContractionBox_mono_strength {B B' ρ Θ γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) (hB : B ≤ B') :
    UniformContractionBox B' ρ Θ γh ζ γr η β :=
  ⟨hbox.hγh_pos, hbox.hγh_le_one, hbox.hζ_pos, hbox.hθ_pos,
    hbox.hθ_le, hbox.hγr_nonneg, hbox.hγr_le, hbox.hβ_nonneg, hbox.hβ_le.trans hB⟩

/-- The box factor is homogeneous of degree one in the strength cap. -/
theorem uniformBoxContractionFactor_mul_strength (c B ρ Θ : ℝ) :
    uniformBoxContractionFactor (c * B) ρ Θ =
      c * uniformBoxContractionFactor B ρ Θ := by
  unfold uniformBoxContractionFactor
  ring

/-- The fresh box factor is exactly twice the `Θ = 2` factor of the
two-thirds sixty-fourth box at the same `B = 1` and `ρ = 1/64`. -/
theorem uniformBoxContractionFactor_threeQuartersSixtyFourthCubicThetaBox_eq_twice_quadratic :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 =
      2 * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 := by
  unfold uniformBoxContractionFactor
  norm_num [Real.rpow_natCast]
  ring

/-- Every member of the `B = 1`, `ρ = 1/64`, `Θ = 2` box lies in the fresh
`Θ = 3` box. -/
theorem twoThirdsSixtyFourthBox_subset_threeQuartersSixtyFourthCubicThetaBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β) :
    UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β :=
  uniformContractionBox_mono_theta hbox (by norm_num)

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates

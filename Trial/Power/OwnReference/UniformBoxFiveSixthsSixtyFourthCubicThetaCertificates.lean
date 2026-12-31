import Trial.Power.OwnReference.UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates

/-!
# Explicit certificates on a five-sixths, sixty-fourth, cubic-theta uniform box

This file works out the fresh box `B = 3/2`, `ρ = 1/64`, `Θ = 3` and its
boundary member `(γh, ζ, γr, η, β) = (5/6, 2, 1/64, 6, 3/2)`.  All three
scalar endpoints `β = B`, `γr = ρ` and `η / ζ = Θ` are attained.  The exact
losses and contraction constants are rational apart from the common factor
`log 2`; the resulting pointwise window also gives a sharpness witness against
a uniform bound `1/31` on the whole box, while a second member
`(γh, ζ, γr, η, β) = (1, 1, 1/64, 3, 3/2)` sharpens this to `1/17`.

The box is genuinely fresh: the angle `γh = 5/6` and the count exponent
`ζ = 2` are combined with the stock rate `γr = 1/64` and the cubic discount
cap `Θ = 3`, and the strength cap is `B = 3/2`, a combination not covered by
the merged log-2, quadratic-theta, cubic-theta, quartic-theta, two-thirds,
one-forty-eighth and three-quarters certificates.  In addition to the
pointwise and uniform certificates we record the exact ratio of the
simultaneous-endpoint constant to the uniform factor, an explicit two-sided
witness window, and new monotonicity laws for `UniformContractionBox` and
`uniformBoxContractionFactor` in the stock rate and discount cap, together
with containment and factor relations to the merged three-quarters and
two-thirds boxes.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates
open scoped Topology NNReal

/-- A convenient rational lower bound for `log 2`. -/
theorem log_two_gt_693147_millionth :
    (693147 / 1000000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- A convenient rational upper bound for `log 2`. -/
theorem log_two_lt_693148_millionth :
    Real.log 2 < (693148 / 1000000 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-- The common start count at the fresh rational tuple. -/
theorem stockStartCount_fiveSixthsSixtyFourthTuple :
    stockStartCount (5 / 6 : ℝ) 2 = 61 / 36 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The hold-tail loss at the fresh rational tuple. -/
theorem stockHoldTailLoss_fiveSixthsSixtyFourthTuple :
    stockHoldTailLoss (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 =
      24114853 / 116214272 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (5/6, 2, 1/64, 6)`. -/
theorem stockHoldLoss_fiveSixthsSixtyFourthTuple :
    stockHoldLoss (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 =
      1552938661 / 7437713408 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at `(γh, ζ, γr, η) = (5/6, 2, 1/64, 6)`. -/
theorem stockUseLoss_fiveSixthsSixtyFourthTuple :
    stockUseLoss (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 =
      205856741 / 929714176 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple (β : ℝ) :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 β =
      93915267 * β / (6211754644 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_fiveSixthsSixtyFourthTuple,
    stockUseLoss_fiveSixthsSixtyFourthTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh boundary tuple belongs to the box `B = 3/2`, `ρ = 1/64`, `Θ = 3`. -/
theorem fiveSixthsSixtyFourthTuple_mem_uniformBox :
    UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3
      (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box has the exact closed form
`3 / (64 * log 2)`. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 =
      3 / (64 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hnum : (3 / 2 : ℝ) * (1 / 64 : ℝ) * (2 : ℝ) ^ (3 : ℝ) = 3 / 16 := by
    norm_num [Real.rpow_natCast]
  rw [hnum]
  field_simp [hlog]
  ring

/-- On the whole fresh box the uniform contraction factor is below `1/14`. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 < 1 / 14 := by
  rw [uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox]
  have hLlo : (693147 / 1000000 : ℝ) < Real.log 2 := log_two_gt_693147_millionth
  have hden : 0 < 64 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  rw [div_lt_iff₀ hden]
  norm_num
  linarith

/-- The fresh box factor lies strictly between `1/15` and `1/14`. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_window :
    (1 / 15 : ℝ) < uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ∧
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 < 1 / 14 := by
  have hLhi : Real.log 2 < (693148 / 1000000 : ℝ) := log_two_lt_693148_millionth
  have hden : 0 < 64 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨?_, uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth⟩
  rw [uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox,
    lt_div_iff₀ hden]
  norm_num
  linarith

/-- At unit strength the exact pointwise contraction constant lies strictly
between `1/46` and `1/45`. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_one :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 1 =
      93915267 / (6211754644 * Real.log 2) := by
  simpa using stockOwnContractionConstant_fiveSixthsSixtyFourthTuple 1

/-- At unit strength the pointwise contraction constant lies strictly between
`1/46` and `1/45`. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_unit_window :
    1 / 46 < stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 1 ∧
      stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 1 < 1 / 45 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_one]
  have hLlo : (693147 / 1000000 : ℝ) < Real.log 2 := log_two_gt_693147_millionth
  have hLhi : Real.log 2 < (693148 / 1000000 : ℝ) := log_two_lt_693148_millionth
  have hden : 0 < 6211754644 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- At the strength endpoint `β = 3/2` the exact pointwise contraction
constant is a simple rational over `log 2`. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) =
      281745801 / (12423509288 * Real.log 2) := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- At the strength endpoint `β = 3/2` the pointwise contraction constant
lies strictly between `1/31` and `1/30`. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves_window :
    1 / 31 < stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) ∧
      stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) < 1 / 30 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves]
  have hLlo : (693147 / 1000000 : ℝ) < Real.log 2 := log_two_gt_693147_millionth
  have hLhi : Real.log 2 < (693148 / 1000000 : ℝ) := log_two_lt_693148_millionth
  have hden : 0 < 12423509288 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- At strength `β = 64` the pointwise contraction constant exceeds one. -/
theorem fiveSixthsSixtyFourthTuple_contraction_gt_one_at_sixtyfour :
    1 < stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 64 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple]
  have hLhi : Real.log 2 < (693148 / 1000000 : ℝ) := log_two_lt_693148_millionth
  have hpos : 0 < 6211754644 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  rw [lt_div_iff₀ hpos]
  norm_num
  nlinarith

/-- Consequently strict contraction fails at the explicit rational strength
`β = 64`. -/
theorem fiveSixthsSixtyFourthTuple_not_contraction_at_sixtyfour :
    ¬ stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 64 < 1 := by
  linarith [fiveSixthsSixtyFourthTuple_contraction_gt_one_at_sixtyfour]

/-- Every member of the fresh box has pointwise contraction constant strictly
below `1/14`. -/
theorem fiveSixthsSixtyFourthBox_stockOwnContractionConstant_lt_fourteenth
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 14 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth

/-- **Sharpness witness.** No constant at most `1/31` bounds the pointwise
contraction constant uniformly on this box: the fresh boundary member violates
it. -/
theorem not_fiveSixthsSixtyFourthBox_uniform_bound_thirtyfirst :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 31 := by
  intro hbound
  have h := hbound (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2)
    fiveSixthsSixtyFourthTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves_window.1]

/-- Strict contraction at the fresh tuple has the exact linear strength
threshold `β < 6211754644 * log 2 / 93915267`. -/
theorem fiveSixthsSixtyFourthTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 β < 1 ↔
      β < 6211754644 * Real.log 2 / 93915267 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 6211754644 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 93915267)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`751322136/1552938661` times the uniform box factor. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_ratio :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) =
      (751322136 / 1552938661) *
        uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves,
    uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The simultaneous-endpoint ratio lies strictly between `2/5` and `1/2`. -/
theorem fiveSixthsSixtyFourthTuple_ratio_window :
    (2 / 5 : ℝ) < 751322136 / 1552938661 ∧
      (751322136 / 1552938661 : ℝ) < 1 / 2 := by
  norm_num

/-- Consequently, at simultaneous endpoints the pointwise contraction
constant lies strictly between `2/5` and `1/2` of the uniform box factor. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_ratio_bounds :
    (2 / 5 : ℝ) * uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 <
        stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) ∧
      stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) <
        (1 / 2 : ℝ) * uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_ratio]
  have hqpos : 0 < uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 := by
    rw [uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hw := fiveSixthsSixtyFourthTuple_ratio_window
  constructor
  · nlinarith
  · nlinarith

/-- The exact gap between the uniform factor and the simultaneous-endpoint
pointwise constant. -/
theorem uniformBoxContractionFactor_sub_fiveSixthsSixtyFourthTuple :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 -
        stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) =
      2404849575 / (99388074304 * Real.log 2) := by
  rw [stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves,
    uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all three endpoints attained simultaneously, the pointwise
constant is strictly below the uniform factor. -/
theorem stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_lt_uniformBox :
    stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) <
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 := by
  have hgap := uniformBoxContractionFactor_sub_fiveSixthsSixtyFourthTuple
  have hpos : 0 < 2404849575 / (99388074304 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem fiveSixthsSixtyFourthTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    fiveSixthsSixtyFourthTuple_mem_uniformBox
    (uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.trans
      (by norm_num))

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial
point. -/
theorem dist_stockOwnIterFrom_fiveSixthsSixtyFourthBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow14 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 ≤
      (1 / 14 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow14) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_fiveSixthsSixtyFourthBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow14 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 ≤
      (1 / 14 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow14) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_fiveSixthsSixtyFourthBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ≤ 1 :=
    (uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le.trans
      (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.trans
      (by norm_num)) n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow14 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 ^ 6 ≤
      (1 / 14 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_lt_fourteenth.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow14) (by norm_num))

/-- At the fresh boundary tuple itself, every unit-interval orbit has the
explicit pointwise geometric majorant `(1/30)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_fiveSixthsSixtyFourthTuple_three_halves_le_thirtieth_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) p) (n : ℕ) :
    dist (stockOwnIterFrom (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) x₀ n) p ≤
      (1 / 30 : ℝ) ^ n := by
  have hp := stockOwnFixedPoint_bounds hfix
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (5 / 6 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 64 : ℝ)) (η := (6 : ℝ))
    (β := (3 / 2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp01 hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_fiveSixthsSixtyFourthTuple_three_halves_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step five on. -/
theorem dist_stockOwnIterFrom_fiveSixthsSixtyFourthTuple_lt_millionth_of_five_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) p) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom (5 / 6 : ℝ) 2 (1 / 64 : ℝ) 6 (3 / 2) x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_fiveSixthsSixtyFourthTuple_three_halves_le_thirtieth_pow
      hx₀ hfix n
  have hpow : (1 / 30 : ℝ) ^ n ≤ (1 / 30 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

/-- The second boundary member `(γh, ζ, γr, η, β) = (1, 1, 1/64, 3, 3/2)`
of the fresh box. -/
theorem oneOneSixtyFourthTuple_mem_uniformBox :
    UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3
      1 1 (1 / 64 : ℝ) 3 (3 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The pointwise contraction constant at `(1, 1, 1/64, 3, 3/2)` is an
explicit rational over `log 2`. -/
theorem stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 64 : ℝ) 3 (3 / 2) =
      455 / (11096 * Real.log 2) := by
  unfold stockOwnContractionConstant
  have hH : stockHoldLoss (1 : ℝ) 1 (1 / 64 : ℝ) 3 = 4161 / 32768 := by
    norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
      Real.rpow_natCast, Real.rpow_neg_natCast]
  have hU : stockUseLoss (1 : ℝ) 1 (1 / 64 : ℝ) 3 = 577 / 4096 := by
    norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
      Real.rpow_natCast, Real.rpow_neg_natCast]
  rw [hH, hU]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- At `(1, 1, 1/64, 3, 3/2)` the pointwise contraction constant lies strictly
between `1/17` and `1/16`. -/
theorem stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves_window :
    1 / 17 < stockOwnContractionConstant (1 : ℝ) 1 (1 / 64 : ℝ) 3 (3 / 2) ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 64 : ℝ) 3 (3 / 2) < 1 / 16 := by
  rw [stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves]
  have hLlo : (693147 / 1000000 : ℝ) < Real.log 2 := log_two_gt_693147_millionth
  have hLhi : Real.log 2 < (693148 / 1000000 : ℝ) := log_two_lt_693148_millionth
  have hden : 0 < 11096 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- **Stronger sharpness witness.** No constant at most `1/17` bounds the
pointwise contraction constant uniformly on the fresh box. -/
theorem not_fiveSixthsSixtyFourthBox_uniform_bound_seventeenth :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 17 := by
  intro hbound
  have h := hbound 1 1 (1 / 64 : ℝ) 3 (3 / 2) oneOneSixtyFourthTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_oneOneSixtyFourthTuple_three_halves_window.1]

/-- Enlarging the stock rate preserves membership in a uniform contraction
box. -/
theorem uniformContractionBox_mono_rate {B ρ ρ' Θ γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) (hρ : ρ ≤ ρ') :
    UniformContractionBox B ρ' Θ γh ζ γr η β :=
  ⟨hbox.hγh_pos, hbox.hγh_le_one, hbox.hζ_pos, hbox.hθ_pos, hbox.hθ_le,
    hbox.hγr_nonneg, hbox.hγr_le.trans hρ, hbox.hβ_nonneg, hbox.hβ_le⟩

/-- The box factor is homogeneous of degree one in the stock rate. -/
theorem uniformBoxContractionFactor_mul_rate (B c ρ Θ : ℝ) :
    uniformBoxContractionFactor B (c * ρ) Θ =
      c * uniformBoxContractionFactor B ρ Θ := by
  unfold uniformBoxContractionFactor
  ring

/-- The box factor is jointly homogeneous of degree one in the strength cap
and the stock rate. -/
theorem uniformBoxContractionFactor_mul_strength_rate (B ρ c d Θ : ℝ) :
    uniformBoxContractionFactor (c * B) (d * ρ) Θ =
      (c * d) * uniformBoxContractionFactor B ρ Θ := by
  unfold uniformBoxContractionFactor
  ring

/-- Enlarging the stock rate increases the uniform box factor. -/
theorem uniformBoxContractionFactor_mono_rate {B ρ ρ' Θ : ℝ}
    (hB : 0 ≤ B) (hρ : ρ ≤ ρ') :
    uniformBoxContractionFactor B ρ Θ ≤ uniformBoxContractionFactor B ρ' Θ := by
  unfold uniformBoxContractionFactor
  have hlog : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hpow : 0 ≤ (2 : ℝ) ^ Θ := (Real.rpow_pos_of_pos (by norm_num) Θ).le
  apply div_le_div_of_nonneg_right ?_ hlog.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ hB) hpow

/-- Enlarging the discount cap increases the uniform box factor. -/
theorem uniformBoxContractionFactor_mono_theta {B ρ Θ Θ' : ℝ}
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hΘ : Θ ≤ Θ') :
    uniformBoxContractionFactor B ρ Θ ≤ uniformBoxContractionFactor B ρ Θ' := by
  unfold uniformBoxContractionFactor
  have hlog : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hpow : (2 : ℝ) ^ Θ ≤ (2 : ℝ) ^ Θ' :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hΘ
  apply div_le_div_of_nonneg_right ?_ hlog.le
  exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hρ)

/-- Enlarging the strength cap increases the uniform box factor. -/
theorem uniformBoxContractionFactor_mono_strength {B B' ρ Θ : ℝ}
    (hρ : 0 ≤ ρ) (hB : B ≤ B') :
    uniformBoxContractionFactor B ρ Θ ≤ uniformBoxContractionFactor B' ρ Θ := by
  unfold uniformBoxContractionFactor
  have hlog : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hpow : 0 ≤ (2 : ℝ) ^ Θ := (Real.rpow_pos_of_pos (by norm_num) Θ).le
  apply div_le_div_of_nonneg_right ?_ hlog.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hρ) hpow

/-- Simultaneously enlarging all three box caps produces a super-box. -/
theorem uniformContractionBox_subset_of_caps
    {B B' ρ ρ' Θ Θ' γh ζ γr η β : ℝ}
    (hB : B ≤ B') (hρ : ρ ≤ ρ') (hΘ : Θ ≤ Θ')
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β) :
    UniformContractionBox B' ρ' Θ' γh ζ γr η β :=
  uniformContractionBox_mono_strength
    (uniformContractionBox_mono_rate
      (uniformContractionBox_mono_theta hbox hΘ) hρ) hB

/-- Every member of the merged three-quarters sixty-fourth box lies in the
fresh strength-enlarged box. -/
theorem threeQuartersSixtyFourthBox_subset_fiveSixthsSixtyFourthBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 3 γh ζ γr η β) :
    UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β :=
  uniformContractionBox_mono_strength hbox (by norm_num)

/-- Every member of the merged two-thirds sixty-fourth box lies in the fresh
cubic-theta box. -/
theorem twoThirdsSixtyFourthBox_subset_fiveSixthsSixtyFourthBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β) :
    UniformContractionBox (3 / 2 : ℝ) (1 / 64 : ℝ) 3 γh ζ γr η β :=
  uniformContractionBox_mono_strength
    (uniformContractionBox_mono_theta hbox (by norm_num : (2 : ℝ) ≤ 3))
    (by norm_num)

/-- The fresh box factor is exactly `3/2` times the merged three-quarters
cubic-theta factor. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_three_halves :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 =
      (3 / 2 : ℝ) * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 3 := by
  have h := uniformBoxContractionFactor_mul_strength
    (3 / 2 : ℝ) 1 (1 / 64 : ℝ) 3
  simpa using h

/-- The fresh box factor is exactly three times the merged two-thirds
sixty-fourth factor. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_three_times_twoThirds :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 =
      3 * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 := by
  unfold uniformBoxContractionFactor
  norm_num [Real.rpow_natCast]
  ring

/-- The fresh box factor is exactly twice the same-strength quadratic-theta
factor `B = 3/2`, `ρ = 1/64`, `Θ = 2`. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthCubicThetaBox_eq_twice_quadratic_strength :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 =
      2 * uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 2 := by
  unfold uniformBoxContractionFactor
  norm_num [Real.rpow_natCast]
  ring

/-- The fresh box factor is exactly twice the quadratic rate factor at the
same rate `ρ = 1/64`, obtained by applying rate homogeneity to the merged
three-quarters relation. -/
theorem uniformBoxContractionFactor_fiveSixthsSixtyFourthBox_rate_doubling :
    uniformBoxContractionFactor (3 / 2 : ℝ) (2 * (1 / 64 : ℝ)) 3 =
      2 * uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 64 : ℝ) 3 :=
  uniformBoxContractionFactor_mul_rate (3 / 2 : ℝ) 2 (1 / 64 : ℝ) 3

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates

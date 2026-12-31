import Trial.Power.OwnReference.UniformBoxSexdecicThetaCertificates

/-!
# A septendecic-theta uniform box at the fresh stock rate `1/2097152`

This file certifies the box `B = 2`, `ρ = 1/2097152`, `Θ = 17` and its
simultaneous-endpoint member `(1, 1, 1/2097152, 17, 2)`.  Unlike the normalized
sexdecic box, this fresh rate gives the exact uniform factor `1 / (32 * log 2)`.
The endpoint constant lies in `(45083/1000000, 45084/1000000)`, giving sharpness
witnesses, and the endpoint/uniform ratio is `4398015053808/4398048608257` with
window `(131070/131071, 131071/131072)`.  The exact gap and contraction threshold
are computed.  Halve-rate/shift-theta and rate-homogeneity laws identify the fresh
factor with one half of both the merged sexdecic and quindecic factors.  Uniform
unique-fixed-point, six-step millionth and explicit `(1/11)^n` majorant certificates
follow.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxSeptendecicFreshRhoThetaCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates
open scoped Topology NNReal

/-- The exact start count at `(γh, ζ) = (1, 1)`. -/
theorem stockStartCount_septendecicFreshRhoTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/2097152, 17)`. -/
theorem stockHoldTailLoss_septendecicFreshRhoTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 =
      2097153 / 274877906944 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/2097152`. -/
theorem stockUseTailLoss_septendecicFreshRhoTuple :
    stockUseTailLoss (1 / 2097152 : ℝ) = 2097153 / 2097152 := by
  norm_num [stockUseTailLoss]

/-- The exact full hold loss at the fresh endpoint parameters. -/
theorem stockHoldLoss_septendecicFreshRhoTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 =
      4398048608257 / 576460752303423488 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at the fresh endpoint parameters. -/
theorem stockUseLoss_septendecicFreshRhoTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 =
      35651585 / 4398046511104 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 β =
      274875940863 * β / (17592194433028 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_septendecicFreshRhoTuple, stockUseLoss_septendecicFreshRhoTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 =
      274875940863 / (8796097216514 * Real.log 2) := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem septendecicFreshRhoTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 2097152 : ℝ) 17
      (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (32 * log 2)`. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 =
      1 / (32 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (17 : ℝ) = 131072 := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in the windows below. -/
theorem log_two_septendecicFreshRho_window :
    (6931471803 / 10000000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 6931471808 / 10000000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `9/200` and `1/11`. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox_window :
    (9 / 200 : ℝ) < uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ∧
      uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 < 1 / 11 := by
  rw [uniformBoxContractionFactor_septendecicFreshRhoBox]
  have hlog := log_two_septendecicFreshRho_window
  have hden : 0 < 32 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 200) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- The fresh uniform factor is strictly below one. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 < 1 := by
  linarith [uniformBoxContractionFactor_septendecicFreshRhoBox_window.2]

/-- At strength two the endpoint constant lies strictly between
`45083/1000000` and `45084/1000000`. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple_two_window :
    (45083 / 1000000 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 <
        45084 / 1000000 := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple_two]
  have hlog := log_two_septendecicFreshRho_window
  have hden : 0 < 8796097216514 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hstep : (45083 / 1000000 : ℝ) * (8796097216514 * Real.log 2) <
        (45083 / 1000000 : ℝ) * (8796097216514 * (6931471808 / 10000000000 : ℝ)) := by
      gcongr
      exact hlog.2
    have hnum : (45083 / 1000000 : ℝ) * (8796097216514 * (6931471808 / 10000000000 : ℝ)) <
        274875940863 := by norm_num
    exact lt_trans hstep hnum
  · rw [div_lt_iff₀ hden]
    have hstep : (45084 / 1000000 : ℝ) * (8796097216514 * (6931471803 / 10000000000 : ℝ)) <
        (45084 / 1000000 : ℝ) * (8796097216514 * Real.log 2) := by
      gcongr
      exact hlog.1
    have hnum : (274875940863 : ℝ) <
        (45084 / 1000000 : ℝ) * (8796097216514 * (6931471803 / 10000000000 : ℝ)) := by norm_num
    exact lt_trans hnum hstep

/-- At strength two the endpoint constant also lies strictly below `1/11`. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple_two_lt_eleventh :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 < 1 / 11 := by
  linarith [stockOwnContractionConstant_septendecicFreshRhoTuple_two_window.2]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem septendecicFreshRhoBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_septendecicFreshRhoBox_window.2

/-- **Sharpness witness.** No constant at most `45083/1000000` bounds the
pointwise contraction constant uniformly on the fresh box. -/
theorem not_septendecicFreshRhoBox_uniform_bound_45083_1000000 :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 45083 / 1000000 := by
  intro hbound
  have h := hbound 1 1 (1 / 2097152 : ℝ) 17 2 septendecicFreshRhoTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_septendecicFreshRhoTuple_two_window.1]

/-- The coarser rational bound `4508/100000` also fails on the septendecicFreshRho box. -/
theorem not_septendecicFreshRhoBox_uniform_bound_4508_100000 :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 4508 / 100000 := by
  intro hbound
  have h := hbound 1 1 (1 / 2097152 : ℝ) 17 2 septendecicFreshRhoTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_septendecicFreshRhoTuple_two_window.1]

/-- The coarser rational bound `9/200` also fails on the septendecicFreshRho box. -/
theorem not_septendecicFreshRhoBox_uniform_bound_nine_two_hundredths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 9 / 200 := by
  intro hbound
  have h := hbound 1 1 (1 / 2097152 : ℝ) 17 2 septendecicFreshRhoTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_septendecicFreshRhoTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem septendecicFreshRhoTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 β < 1 ↔
      β < 17592194433028 * Real.log 2 / 274875940863 := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 17592194433028 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 274875940863)]
  constructor <;> intro h <;> nlinarith

/-- The exact contraction threshold lies in the rational window
`(44361/1000, 44362/1000)`. -/
theorem septendecicFreshRhoTuple_contraction_threshold_window :
    (44361 / 1000 : ℝ) < 17592194433028 * Real.log 2 / 274875940863 ∧
      (17592194433028 * Real.log 2 / 274875940863 : ℝ) < 44362 / 1000 := by
  have hlog := log_two_septendecicFreshRho_window
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 274875940863)]
    have hstep : (44361 / 1000 : ℝ) * 274875940863 <
        17592194433028 * (6931471803 / 10000000000 : ℝ) := by norm_num
    have hmono : 17592194433028 * (6931471803 / 10000000000 : ℝ) <
        17592194433028 * Real.log 2 := by
      gcongr
      exact hlog.1
    exact lt_trans hstep hmono
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 274875940863)]
    have hstep : 17592194433028 * Real.log 2 <
        17592194433028 * (6931471808 / 10000000000 : ℝ) := by
      gcongr
      exact hlog.2
    have hnum : 17592194433028 * (6931471808 / 10000000000 : ℝ) <
        (44362 / 1000 : ℝ) * 274875940863 := by norm_num
    exact lt_trans hstep hnum

/-- At the simultaneous endpoints, the pointwise constant is exactly
`4398015053808/4398048608257` times the uniform box factor. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 =
      (4398015053808 / 4398048608257) *
        uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple_two, uniformBoxContractionFactor_septendecicFreshRhoBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio has the tight rational window `(131070/131071, 131071/131072)`. -/
theorem septendecicFreshRhoTuple_ratio_window :
    (131070 / 131071 : ℝ) < 4398015053808 / 4398048608257 ∧
      (4398015053808 / 4398048608257 : ℝ) < 131071 / 131072 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_septendecicFreshRhoTuple :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 =
        33554449 / (140737555464224 * Real.log 2) := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple_two, uniformBoxContractionFactor_septendecicFreshRhoBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all scalar endpoints attained, the pointwise constant is strictly
below the uniform factor. -/
theorem stockOwnContractionConstant_septendecicFreshRhoTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 <
      uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 := by
  have hgap := uniformBoxContractionFactor_sub_septendecicFreshRhoTuple
  have hpos : 0 < 33554449 / (140737555464224 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The exact gap is `33554449/4398048608257` times the uniform factor itself. -/
theorem uniformBoxContractionFactor_sub_septendecicFreshRhoTuple_eq_ratio :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 =
        (33554449 / 4398048608257) *
          uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 := by
  rw [stockOwnContractionConstant_septendecicFreshRhoTuple_ratio]
  ring

/-- The fresh factor is one half of the merged sexdecic-box factor.  The
first step is the generic halve-rate/shift-theta law; the second is homogeneity
in the stock rate. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox_eq_half_sexdecicBox :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 =
      (1 / 2) * uniformBoxContractionFactor 2 (1 / 524288 : ℝ) 16 := by
  calc
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 =
        uniformBoxContractionFactor 2 (1 / 1048576 : ℝ) 16 := by
      have h := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
        (2 : ℝ) (1 / 1048576 : ℝ) 16
      simpa only [show (1 / 1048576 : ℝ) / 2 = 1 / 2097152 by norm_num,
        show (16 : ℝ) + 1 = 17 by norm_num] using h
    _ = (1 / 2) * uniformBoxContractionFactor 2 (1 / 524288 : ℝ) 16 := by
      have h := uniformBoxContractionFactor_mul_rate 2 (1 / 2 : ℝ) (1 / 524288 : ℝ) 16
      simpa only [show (1 / 2 : ℝ) * (1 / 524288 : ℝ) = 1 / 1048576 by norm_num] using h

/-- Composing with the merged sexdecic/quindecic identity also identifies the
fresh factor with one half of the quindecic-box factor. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox_eq_half_quindecicBox :
    uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 =
      (1 / 2) * uniformBoxContractionFactor 2 (1 / 262144 : ℝ) 15 := by
  rw [uniformBoxContractionFactor_septendecicFreshRhoBox_eq_half_sexdecicBox]
  rw [SafeAgents.StockChain.OwnFixedPoint.UniformBoxSexdecicThetaCertificates.uniformBoxContractionFactor_sexdecicBox_eq_quindecicBox]

/-- Every iterated halving of the stock rate together with the same shift of
the discount cap from the septendecicFreshRho box keeps the uniform factor `1/(32 log 2)`. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoScaled (n : ℕ) :
    uniformBoxContractionFactor 2 ((1 / 2097152 : ℝ) / (2 : ℝ) ^ n) (17 + n) =
      1 / (32 * Real.log 2) := by
  rw [SafeAgents.StockChain.OwnFixedPoint.UniformBoxDecicThetaCertificates.uniformBoxContractionFactor_halve_rate_iterate,
    uniformBoxContractionFactor_septendecicFreshRhoBox]

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem septendecicFreshRhoBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 1048576 : ℝ) 17 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_septendecicFreshRhoBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 1048576 : ℝ) 17 =
      2 * uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 2097152 : ℝ) 17
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem septendecicFreshRhoTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    septendecicFreshRhoTuple_mem_uniformBox uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_septendecicFreshRhoBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_septendecicFreshRhoBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ≤ 1 :=
    uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septendecicFreshRhoBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_septendecicFreshRhoBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ≤ 1 :=
    uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septendecicFreshRhoBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_septendecicFreshRhoBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 2097152 : ℝ) 17 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ≤ 1 :=
    uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_septendecicFreshRhoBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 2097152 : ℝ) 17 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septendecicFreshRhoBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_septendecicFreshRhoTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 2097152 : ℝ)) (η := (17 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_septendecicFreshRhoTuple_two_lt_eleventh.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_septendecicFreshRhoTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 2097152 : ℝ) 17 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_septendecicFreshRhoTuple_le_eleventh_pow
      hx₀ hfix n
  have hpow : (1 / 11 : ℝ) ^ n ≤ (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxSeptendecicFreshRhoThetaCertificates

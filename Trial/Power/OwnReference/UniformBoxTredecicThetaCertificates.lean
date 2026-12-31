import Trial.Power.OwnReference.UniformBoxDuodecicThetaCertificates

/-!
# A tredecic-theta uniform box at stock rate one 65536th

This file certifies the fresh box `B = 2`, `ρ = 1/65536`, `Θ = 13` and its
simultaneous-endpoint member `(1, 1, 1/65536, 13, 2)`.  The exact losses and
pointwise contraction constant are rational multiples of `1 / log 2`.
The uniform factor is `1 / (16 * log 2)`, strictly below `1/11`.  The endpoint
constant lies in `(90157/1000000, 90159/1000000)`, so `90157/1000000` is not a
uniform bound.  The endpoint/uniform ratio is `4294508536/4295032833`, with
window `(8190/8191, 8191/8192)`, and the exact gap and contraction threshold are
also computed.  The halve-rate/shift-theta law identifies the uniform factor
with the merged duodecic box (and hence the undecic box); unique-fixed-point,
six-step millionth and explicit `(1/11)^n` majorant certificates follow uniformly
over the fresh box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxTredecicThetaCertificates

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
theorem stockStartCount_tredecicTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/65536, 13)`. -/
theorem stockHoldTailLoss_tredecicTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 65536 : ℝ) 13 =
      65537 / 536870912 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/65536`. -/
theorem stockUseTailLoss_tredecicTuple :
    stockUseTailLoss (1 / 65536 : ℝ) = 65537 / 65536 := by
  norm_num [stockUseTailLoss]

/-- The exact full hold loss at the fresh endpoint parameters. -/
theorem stockHoldLoss_tredecicTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 65536 : ℝ) 13 =
      4295032833 / 35184372088832 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at the fresh endpoint parameters. -/
theorem stockUseLoss_tredecicTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 65536 : ℝ) 13 =
      589825 / 4294967296 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_tredecicTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 β =
      536813567 * β / (17180131332 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_tredecicTuple, stockUseLoss_tredecicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_tredecicTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 =
      536813567 / (8590065666 * Real.log 2) := by
  rw [stockOwnContractionConstant_tredecicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem tredecicTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 65536 : ℝ) 13
      (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_tredecicBox :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (13 : ℝ) = 8192 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in the windows below. -/
theorem log_two_tredecic_window :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `9/100` and `1/11`. -/
theorem uniformBoxContractionFactor_tredecicBox_window :
    (9 / 100 : ℝ) < uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ∧
      uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 < 1 / 11 := by
  rw [uniformBoxContractionFactor_tredecicBox]
  have hlog := log_two_tredecic_window
  have hden : 0 < 16 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- The fresh uniform factor is strictly below one. -/
theorem uniformBoxContractionFactor_tredecicBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 < 1 := by
  linarith [uniformBoxContractionFactor_tredecicBox_window.2]

/-- At strength two the endpoint constant lies strictly between
`90157/1000000` and `90159/1000000`. -/
theorem stockOwnContractionConstant_tredecicTuple_two_window :
    (90157 / 1000000 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 <
        90159 / 1000000 := by
  rw [stockOwnContractionConstant_tredecicTuple_two]
  have hlog := log_two_tredecic_window
  have hden : 0 < 8590065666 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hstep : (90157 / 1000000 : ℝ) * (8590065666 * Real.log 2) <
        (90157 / 1000000 : ℝ) * (8590065666 * (693148 / 1000000 : ℝ)) := by
      gcongr
      exact hlog.2
    have hnum : (90157 / 1000000 : ℝ) * (8590065666 * (693148 / 1000000 : ℝ)) <
        536813567 := by norm_num
    exact lt_trans hstep hnum
  · rw [div_lt_iff₀ hden]
    have hstep : (90159 / 1000000 : ℝ) * (8590065666 * (693147 / 1000000 : ℝ)) <
        (90159 / 1000000 : ℝ) * (8590065666 * Real.log 2) := by
      gcongr
      exact hlog.1
    have hnum : (536813567 : ℝ) <
        (90159 / 1000000 : ℝ) * (8590065666 * (693147 / 1000000 : ℝ)) := by norm_num
    exact lt_trans hnum hstep

/-- At strength two the endpoint constant also lies strictly below `1/11`. -/
theorem stockOwnContractionConstant_tredecicTuple_two_lt_eleventh :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 < 1 / 11 := by
  linarith [stockOwnContractionConstant_tredecicTuple_two_window.2]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem tredecicBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_tredecicBox_window.2

/-- **Sharpness witness.** No constant at most `90157/1000000` bounds the
pointwise contraction constant uniformly on the fresh box. -/
theorem not_tredecicBox_uniform_bound_90157_1000000 :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 90157 / 1000000 := by
  intro hbound
  have h := hbound 1 1 (1 / 65536 : ℝ) 13 2 tredecicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_tredecicTuple_two_window.1]

/-- The coarser rational bound `9015/100000` also fails on the tredecic box. -/
theorem not_tredecicBox_uniform_bound_9015_100000 :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 9015 / 100000 := by
  intro hbound
  have h := hbound 1 1 (1 / 65536 : ℝ) 13 2 tredecicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_tredecicTuple_two_window.1]

/-- The coarser rational bound `9/100` also fails on the tredecic box. -/
theorem not_tredecicBox_uniform_bound_nine_hundredths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 9 / 100 := by
  intro hbound
  have h := hbound 1 1 (1 / 65536 : ℝ) 13 2 tredecicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_tredecicTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem tredecicTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 β < 1 ↔
      β < 17180131332 * Real.log 2 / 536813567 := by
  rw [stockOwnContractionConstant_tredecicTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 17180131332 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 536813567)]
  constructor <;> intro h <;> nlinarith

/-- The exact contraction threshold lies in the rational window
`(22183/1000, 22184/1000)`. -/
theorem tredecicTuple_contraction_threshold_window :
    (22183 / 1000 : ℝ) < 17180131332 * Real.log 2 / 536813567 ∧
      (17180131332 * Real.log 2 / 536813567 : ℝ) < 22184 / 1000 := by
  have hlog := log_two_tredecic_window
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 536813567)]
    have hstep : (22183 / 1000 : ℝ) * 536813567 <
        17180131332 * (693147 / 1000000 : ℝ) := by norm_num
    have hmono : 17180131332 * (693147 / 1000000 : ℝ) <
        17180131332 * Real.log 2 := by
      gcongr
      exact hlog.1
    exact lt_trans hstep hmono
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 536813567)]
    have hstep : 17180131332 * Real.log 2 <
        17180131332 * (693148 / 1000000 : ℝ) := by
      gcongr
      exact hlog.2
    have hnum : 17180131332 * (693148 / 1000000 : ℝ) <
        (22184 / 1000 : ℝ) * 536813567 := by norm_num
    exact lt_trans hstep hnum

/-- At the simultaneous endpoints, the pointwise constant is exactly
`4294508536/4295032833` times the uniform box factor. -/
theorem stockOwnContractionConstant_tredecicTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 =
      (4294508536 / 4295032833) *
        uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 := by
  rw [stockOwnContractionConstant_tredecicTuple_two, uniformBoxContractionFactor_tredecicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio has the tight rational window `(8190/8191, 8191/8192)`. -/
theorem tredecicTuple_ratio_window :
    (8190 / 8191 : ℝ) < 4294508536 / 4295032833 ∧
      (4294508536 / 4295032833 : ℝ) < 8191 / 8192 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_tredecicTuple :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 =
        524297 / (68720525328 * Real.log 2) := by
  rw [stockOwnContractionConstant_tredecicTuple_two, uniformBoxContractionFactor_tredecicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all scalar endpoints attained, the pointwise constant is strictly
below the uniform factor. -/
theorem stockOwnContractionConstant_tredecicTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 <
      uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 := by
  have hgap := uniformBoxContractionFactor_sub_tredecicTuple
  have hpos : 0 < 524297 / (68720525328 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The exact gap is `524297/4295032833` times the uniform factor itself. -/
theorem uniformBoxContractionFactor_sub_tredecicTuple_eq_ratio :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 =
        (524297 / 4295032833) *
          uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 := by
  rw [stockOwnContractionConstant_tredecicTuple_ratio]
  ring

/-- The merged halve-rate/shift-theta law identifies the fresh tredecic uniform
factor with the duodecic-box factor. -/
theorem uniformBoxContractionFactor_tredecicBox_eq_duodecicBox :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 =
      uniformBoxContractionFactor 2 (1 / 32768 : ℝ) 12 := by
  have h := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
    (2 : ℝ) (1 / 32768 : ℝ) 12
  simpa only [show (1 / 32768 : ℝ) / 2 = 1 / 65536 by norm_num,
    show (12 : ℝ) + 1 = 13 by norm_num] using h

/-- Composing with the merged duodecic identity also identifies the tredecic
uniform factor with the undecic-box factor. -/
theorem uniformBoxContractionFactor_tredecicBox_eq_undecicBox :
    uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 =
      uniformBoxContractionFactor 2 (1 / 16384 : ℝ) 11 := by
  rw [uniformBoxContractionFactor_tredecicBox_eq_duodecicBox]
  exact SafeAgents.StockChain.OwnFixedPoint.UniformBoxDuodecicThetaCertificates.uniformBoxContractionFactor_duodecicBox_eq_undecicBox

/-- Every iterated halving of the stock rate together with the same shift of
the discount cap from the tredecic box keeps the uniform factor `1/(16 log 2)`. -/
theorem uniformBoxContractionFactor_tredecicScaled (n : ℕ) :
    uniformBoxContractionFactor 2 ((1 / 65536 : ℝ) / (2 : ℝ) ^ n) (13 + n) =
      1 / (16 * Real.log 2) := by
  rw [SafeAgents.StockChain.OwnFixedPoint.UniformBoxDecicThetaCertificates.uniformBoxContractionFactor_halve_rate_iterate,
    uniformBoxContractionFactor_tredecicBox]

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem tredecicBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 32768 : ℝ) 13 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_tredecicBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 32768 : ℝ) 13 =
      2 * uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 65536 : ℝ) 13
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem tredecicTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    tredecicTuple_mem_uniformBox uniformBoxContractionFactor_tredecicBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_tredecicBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_tredecicBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_tredecicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ≤ 1 :=
    uniformBoxContractionFactor_tredecicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_tredecicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_tredecicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ≤ 1 :=
    uniformBoxContractionFactor_tredecicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_tredecicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_tredecicBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 65536 : ℝ) 13 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ≤ 1 :=
    uniformBoxContractionFactor_tredecicBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_tredecicBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 65536 : ℝ) 13 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_tredecicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_tredecicTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 65536 : ℝ)) (η := (13 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_tredecicTuple_two_lt_eleventh.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_tredecicTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 65536 : ℝ) 13 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_tredecicTuple_le_eleventh_pow
      hx₀ hfix n
  have hpow : (1 / 11 : ℝ) ^ n ≤ (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxTredecicThetaCertificates

import Trial.Power.OwnReference.UniformBoxQuinticThetaCertificates

/-!
# A sextic-theta uniform box at stock rate one 512th

This file certifies the fresh box `B = 2`, `ρ = 1/512`, `Θ = 6` and its
simultaneous-endpoint member `(1, 1, 1/512, 6, 2)`.  The exact losses and
pointwise contraction constants are rational multiples of `1 / log 2`.
The uniform factor is `1 / (16 * log 2)`, strictly below `1/11`, while the
endpoint constant is strictly above `7/80`; thus `7/80` is not a uniform
bound.  The endpoint/uniform ratio is `258552/262657`, just below `63/64`.
The halve-rate/shift-theta law identifies the uniform factor with the merged
quintic box, and the usual unique-fixed-point and six-step millionth
certificates follow uniformly over the fresh box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxSexticThetaCertificates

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
theorem stockStartCount_sexticTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/512, 6)`. -/
theorem stockHoldTailLoss_sexticTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 512 : ℝ) 6 = 513 / 32768 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/512`. -/
theorem stockUseTailLoss_sexticTuple :
    stockUseTailLoss (1 / 512 : ℝ) = 513 / 512 := by
  norm_num [stockUseTailLoss]

/-- The exact full hold loss at the fresh endpoint parameters. -/
theorem stockHoldLoss_sexticTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 512 : ℝ) 6 = 262657 / 16777216 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at the fresh endpoint parameters. -/
theorem stockUseLoss_sexticTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 512 : ℝ) 6 = 4609 / 262144 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_sexticTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 β =
      32319 * β / (1050628 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_sexticTuple, stockUseLoss_sexticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_sexticTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 =
      32319 / (525314 * Real.log 2) := by
  rw [stockOwnContractionConstant_sexticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem sexticTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 512 : ℝ) 6
      (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_sexticBox :
    uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (6 : ℝ) = 64 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh uniform factor lies strictly between `9/100` and `1/11`. -/
theorem uniformBoxContractionFactor_sexticBox_window :
    (9 / 100 : ℝ) < uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ∧
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 < 1 / 11 := by
  rw [uniformBoxContractionFactor_sexticBox]
  have hlog := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.log_two_quintic_window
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
theorem uniformBoxContractionFactor_sexticBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 < 1 := by
  linarith [uniformBoxContractionFactor_sexticBox_window.2]

/-- At strength two the endpoint constant lies strictly between `7/80` and `1/11`. -/
theorem stockOwnContractionConstant_sexticTuple_two_window :
    (7 / 80 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 < 1 / 11 := by
  rw [stockOwnContractionConstant_sexticTuple_two]
  have hlog := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.log_two_quintic_window
  have hden : 0 < 525314 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 80) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem sexticBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_sexticBox_window.2

/-- **Sharpness witness.** No constant at most `7/80` bounds the pointwise
contraction constant uniformly on the fresh box. -/
theorem not_sexticBox_uniform_bound_seven_eightieths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 7 / 80 := by
  intro hbound
  have h := hbound 1 1 (1 / 512 : ℝ) 6 2 sexticTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_sexticTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem sexticTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 β < 1 ↔
      β < 1050628 * Real.log 2 / 32319 := by
  rw [stockOwnContractionConstant_sexticTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 1050628 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 32319)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`258552/262657` times the uniform box factor. -/
theorem stockOwnContractionConstant_sexticTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 =
      (258552 / 262657) * uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 := by
  rw [stockOwnContractionConstant_sexticTuple_two, uniformBoxContractionFactor_sexticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio has the tight rational window `(125/127, 63/64)`. -/
theorem sexticTuple_ratio_window :
    (125 / 127 : ℝ) < 258552 / 262657 ∧
      (258552 / 262657 : ℝ) < 63 / 64 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_sexticTuple :
    uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 =
        4105 / (4202512 * Real.log 2) := by
  rw [stockOwnContractionConstant_sexticTuple_two, uniformBoxContractionFactor_sexticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all scalar endpoints attained, the pointwise constant is strictly
below the uniform factor. -/
theorem stockOwnContractionConstant_sexticTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 <
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 := by
  have hgap := uniformBoxContractionFactor_sub_sexticTuple
  have hpos : 0 < 4105 / (4202512 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The merged halve-rate/shift-theta law identifies the fresh uniform factor
with the quintic-box factor. -/
theorem uniformBoxContractionFactor_sexticBox_eq_quinticBox :
    uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 =
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 := by
  have h := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
    (2 : ℝ) (1 / 256 : ℝ) 5
  simpa only [show (1 / 256 : ℝ) / 2 = 1 / 512 by norm_num,
    show (5 : ℝ) + 1 = 6 by norm_num] using h

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem sexticBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 256 : ℝ) 6 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_sexticBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 6 =
      2 * uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 512 : ℝ) 6
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem sexticTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    sexticTuple_mem_uniformBox uniformBoxContractionFactor_sexticBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_sexticBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_sexticBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_sexticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ≤ 1 :=
    uniformBoxContractionFactor_sexticBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_sexticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_sexticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ≤ 1 :=
    uniformBoxContractionFactor_sexticBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_sexticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_sexticBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 512 : ℝ) 6 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ≤ 1 :=
    uniformBoxContractionFactor_sexticBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_sexticBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_sexticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_sexticTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 512 : ℝ) 6 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 512 : ℝ)) (η := (6 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_sexticTuple_two_window.2.le n)

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxSexticThetaCertificates

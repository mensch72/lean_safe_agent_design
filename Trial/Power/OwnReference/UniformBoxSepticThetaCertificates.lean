import Trial.Power.OwnReference.UniformBoxSexticThetaCertificates

/-!
# A septic-theta uniform box at stock rate one 1024th

This file certifies the fresh box `B = 2`, `ρ = 1/1024`, `Θ = 7` and its
simultaneous-endpoint member `(1, 1, 1/1024, 7, 2)`.  The exact losses and
pointwise contraction constants are rational multiples of `1 / log 2`.
The uniform factor is `1 / (16 * log 2)`, strictly below `1/11`, while the
endpoint constant is strictly above `4/45`; thus `4/45` is not a uniform
bound.  The endpoint/uniform ratio is `1041400/1049601`, just below `127/128`.
The halve-rate/shift-theta law identifies the uniform factor with the merged
sextic box, and the usual unique-fixed-point and six-step millionth
certificates follow uniformly over the fresh box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxSepticThetaCertificates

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
theorem stockStartCount_septicTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/1024, 7)`. -/
theorem stockHoldTailLoss_septicTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 1024 : ℝ) 7 = 1025 / 131072 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/1024`. -/
theorem stockUseTailLoss_septicTuple :
    stockUseTailLoss (1 / 1024 : ℝ) = 1025 / 1024 := by
  norm_num [stockUseTailLoss]

/-- The exact full hold loss at the fresh endpoint parameters. -/
theorem stockHoldLoss_septicTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 1024 : ℝ) 7 = 1049601 / 134217728 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at the fresh endpoint parameters. -/
theorem stockUseLoss_septicTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 1024 : ℝ) 7 = 9217 / 1048576 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_septicTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 β =
      130175 * β / (4198404 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_septicTuple, stockUseLoss_septicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_septicTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 =
      130175 / (2099202 * Real.log 2) := by
  rw [stockOwnContractionConstant_septicTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem septicTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 1024 : ℝ) 7
      (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_septicBox :
    uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in the windows below. -/
theorem log_two_septic_window :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `9/100` and `1/11`. -/
theorem uniformBoxContractionFactor_septicBox_window :
    (9 / 100 : ℝ) < uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ∧
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 < 1 / 11 := by
  rw [uniformBoxContractionFactor_septicBox]
  have hlog := log_two_septic_window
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
theorem uniformBoxContractionFactor_septicBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 < 1 := by
  linarith [uniformBoxContractionFactor_septicBox_window.2]

/-- At strength two the endpoint constant lies strictly between `4/45` and
`9/100`. -/
theorem stockOwnContractionConstant_septicTuple_two_window :
    (4 / 45 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 < 9 / 100 := by
  rw [stockOwnContractionConstant_septicTuple_two]
  have hlog := log_two_septic_window
  have hden : 0 < 2099202 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hstep : (4 / 45 : ℝ) * (2099202 * Real.log 2) <
        (4 / 45 : ℝ) * (2099202 * (693148 / 1000000 : ℝ)) := by
      gcongr
      exact hlog.2
    have hnum : (4 / 45 : ℝ) * (2099202 * (693148 / 1000000 : ℝ)) <
        130175 := by norm_num
    exact lt_trans hstep hnum
  · rw [div_lt_iff₀ hden]
    have hstep : (9 / 100 : ℝ) * (2099202 * (693147 / 1000000 : ℝ)) <
        (9 / 100 : ℝ) * (2099202 * Real.log 2) := by
      gcongr
      exact hlog.1
    have hnum : (130175 : ℝ) <
        (9 / 100 : ℝ) * (2099202 * (693147 / 1000000 : ℝ)) := by norm_num
    exact lt_trans hnum hstep

/-- At strength two the endpoint constant also lies strictly below `1/11`. -/
theorem stockOwnContractionConstant_septicTuple_two_lt_eleventh :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 < 1 / 11 := by
  linarith [stockOwnContractionConstant_septicTuple_two_window.2]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem septicBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_septicBox_window.2

/-- **Sharpness witness.** No constant at most `4/45` bounds the pointwise
contraction constant uniformly on the fresh box. -/
theorem not_septicBox_uniform_bound_four_forty_fifths :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 4 / 45 := by
  intro hbound
  have h := hbound 1 1 (1 / 1024 : ℝ) 7 2 septicTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_septicTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem septicTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 β < 1 ↔
      β < 4198404 * Real.log 2 / 130175 := by
  rw [stockOwnContractionConstant_septicTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 4198404 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 130175)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`1041400/1049601` times the uniform box factor. -/
theorem stockOwnContractionConstant_septicTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 =
      (1041400 / 1049601) * uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 := by
  rw [stockOwnContractionConstant_septicTuple_two, uniformBoxContractionFactor_septicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio has the tight rational window `(124/125, 127/128)`. -/
theorem septicTuple_ratio_window :
    (124 / 125 : ℝ) < 1041400 / 1049601 ∧
      (1041400 / 1049601 : ℝ) < 127 / 128 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_septicTuple :
    uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 =
        8201 / (16793616 * Real.log 2) := by
  rw [stockOwnContractionConstant_septicTuple_two, uniformBoxContractionFactor_septicBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all scalar endpoints attained, the pointwise constant is strictly
below the uniform factor. -/
theorem stockOwnContractionConstant_septicTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 <
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 := by
  have hgap := uniformBoxContractionFactor_sub_septicTuple
  have hpos : 0 < 8201 / (16793616 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The merged halve-rate/shift-theta law identifies the fresh uniform factor
with the sextic-box factor. -/
theorem uniformBoxContractionFactor_septicBox_eq_sexticBox :
    uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 =
      uniformBoxContractionFactor 2 (1 / 512 : ℝ) 6 := by
  have h := SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates.uniformBoxContractionFactor_halve_rate_succ_theta
    (2 : ℝ) (1 / 512 : ℝ) 6
  simpa only [show (1 / 512 : ℝ) / 2 = 1 / 1024 by norm_num,
    show (6 : ℝ) + 1 = 7 by norm_num] using h

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem septicBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 512 : ℝ) 7 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_septicBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 512 : ℝ) 7 =
      2 * uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 1024 : ℝ) 7
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem septicTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    septicTuple_mem_uniformBox uniformBoxContractionFactor_septicBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_septicBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_septicBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_septicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ≤ 1 :=
    uniformBoxContractionFactor_septicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_septicBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ≤ 1 :=
    uniformBoxContractionFactor_septicBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_septicBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 1024 : ℝ) 7 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ≤ 1 :=
    uniformBoxContractionFactor_septicBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_septicBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 1024 : ℝ) 7 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_septicBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_septicTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 1024 : ℝ)) (η := (7 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_septicTuple_two_lt_eleventh.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_septicTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 1024 : ℝ) 7 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_septicTuple_le_eleventh_pow
      hx₀ hfix n
  have hpow : (1 / 11 : ℝ) ^ n ≤ (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxSepticThetaCertificates

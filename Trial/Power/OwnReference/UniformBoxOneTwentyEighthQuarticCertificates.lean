import Trial.Power.OwnReference.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates

/-!
# A quartic-theta uniform box at stock rate one 128th

This file certifies the fresh box `B = 2`, `ρ = 1/128`, `Θ = 4` and its
simultaneous-endpoint member
`(γh, ζ, γr, η, β) = (1, 1, 1/128, 4, 2)`.  The exact losses and the
pointwise contraction law are rational apart from the common factor `log 2`.
The uniform factor is `1 / (16 * log 2)`, while the endpoint pointwise
constant is `1935 / (33026 * log 2)`.  Their ratio and gap are explicit, and
the endpoint also gives a rational sharpness witness.  The final two algebraic
laws relate this box to the merged quartic box at rate `1/32` by the general
rate-homogeneity and box-monotonicity theorems.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxOneTwentyEighthQuarticCertificates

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

/-- The exact hold loss at `(γh, ζ, γr, η) = (1, 1, 1/128, 4)`. -/
theorem stockHoldLoss_oneOneOneTwentyEighthQuarticTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 128 : ℝ) 4 = 16513 / 262144 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use loss at `(γh, ζ, γr, η) = (1, 1, 1/128, 4)`. -/
theorem stockUseLoss_oneOneOneTwentyEighthQuarticTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 128 : ℝ) 4 = 1153 / 16384 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 β =
      1935 * β / (66052 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_oneOneOneTwentyEighthQuarticTuple,
    stockUseLoss_oneOneOneTwentyEighthQuarticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At the boundary strength `β = 2`, the pointwise constant has a short exact form. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 =
      1935 / (33026 * Real.log 2) := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem oneOneOneTwentyEighthQuarticTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 128 : ℝ) 4
      (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox :
    uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in all the following windows. -/
theorem log_two_oneTwentyEighthQuartic_window :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `1/12` and `1/11`. -/
theorem uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window :
    1 / 12 < uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ∧
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 < 1 / 11 := by
  rw [uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox]
  have hlog := log_two_oneTwentyEighthQuartic_window
  have hden : 0 < 16 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- At strength two the pointwise constant lies strictly between `1/12` and `2/23`. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two_window :
    1 / 12 < stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 < 2 / 23 := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two]
  have hlog := log_two_oneTwentyEighthQuartic_window
  have hden : 0 < 33026 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 23)]
    norm_num
    linarith [hlog.1]

/-- Every member of the fresh box has pointwise contraction constant below `1/11`. -/
theorem oneOneOneTwentyEighthQuarticBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2

/-- **Sharpness witness.** No constant at most `1/12` bounds the pointwise
contraction constant uniformly on the fresh box. -/
theorem not_oneOneOneTwentyEighthQuarticBox_uniform_bound_twelfth :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 12 := by
  intro hbound
  have h := hbound 1 1 (1 / 128 : ℝ) 4 2
    oneOneOneTwentyEighthQuarticTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem oneOneOneTwentyEighthQuarticTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 β < 1 ↔
      β < 66052 * Real.log 2 / 1935 := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 66052 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1935)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`15480/16513` times the uniform box factor. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 =
      (15480 / 16513) *
        uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two,
    uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The exact endpoint ratio lies strictly between `14/15` and `16/17`. -/
theorem oneOneOneTwentyEighthQuarticTuple_ratio_window :
    (14 / 15 : ℝ) < 15480 / 16513 ∧
      (15480 / 16513 : ℝ) < 16 / 17 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise constant. -/
theorem uniformBoxContractionFactor_sub_oneOneOneTwentyEighthQuarticTuple :
    uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 =
        1033 / (264208 * Real.log 2) := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two,
    uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Even with all three scalar endpoints attained, the pointwise constant is
strictly below the uniform factor. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 <
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 := by
  have hgap := uniformBoxContractionFactor_sub_oneOneOneTwentyEighthQuarticTuple
  have hpos : 0 < 1033 / (264208 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh factor is one quarter of the merged quartic factor at rate `1/32`,
by the general rate-homogeneity law. -/
theorem uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_eq_quarter :
    uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 =
      (1 / 4) * uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 := by
  have h := uniformBoxContractionFactor_mul_rate
    (2 : ℝ) (1 / 4 : ℝ) (1 / 32 : ℝ) 4
  norm_num at h
  exact h

/-- Every member of the fresh smaller-rate box belongs to the merged quartic
box at rate `1/32`. -/
theorem oneOneOneTwentyEighthQuarticBox_subset_quarticThetaNonUnitBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- The endpoint pointwise constant lies between `14/15` and `16/17` of the
uniform factor. -/
theorem stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_ratio_bounds :
    (14 / 15 : ℝ) * uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 <
        (16 / 17 : ℝ) * uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 := by
  rw [stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_ratio]
  have hqpos : 0 < uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 := by
    rw [uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hw := oneOneOneTwentyEighthQuarticTuple_ratio_window
  constructor <;> nlinarith

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem oneOneOneTwentyEighthQuarticTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    oneOneOneTwentyEighthQuarticTuple_mem_uniformBox
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.trans
      (by norm_num))

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_oneOneOneTwentyEighthQuarticBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.trans
      (by norm_num))

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_oneOneOneTwentyEighthQuarticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ≤ 1 :=
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_oneOneOneTwentyEighthQuarticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ≤ 1 :=
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_oneOneOneTwentyEighthQuarticBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 128 : ℝ) 4 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ≤ 1 :=
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le.trans
      (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.trans
      (by norm_num)) n
  have hpow : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_oneOneOneTwentyEighthQuarticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(2/23)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_oneOneOneTwentyEighthQuarticTuple_le_two_twentythirds_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 x₀ n) p ≤
      (2 / 23 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 128 : ℝ)) (η := (4 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_oneOneOneTwentyEighthQuarticTuple_two_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_oneOneOneTwentyEighthQuarticTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 128 : ℝ) 4 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_oneOneOneTwentyEighthQuarticTuple_le_two_twentythirds_pow
      hx₀ hfix n
  have hpow : (2 / 23 : ℝ) ^ n ≤ (2 / 23 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxOneTwentyEighthQuarticCertificates

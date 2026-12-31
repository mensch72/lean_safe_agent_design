import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# Explicit certificates on a two-thirds, sixty-fourth uniform box

This file works out the fresh box `B = 1`, `ρ = 1/64`, `Θ = 2` and its
boundary member `(γh, ζ, γr, η, β) = (2/3, 2, 1/64, 4, 1)`.  All three
scalar endpoints `β = B`, `γr = ρ` and `η / ζ = Θ` are attained.  The exact
losses and contraction constants are rational apart from the common factor
`log 2`; the resulting pointwise window also gives a sharpness witness against
a uniform bound `1/180` on the whole box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsSixtyFourthCertificates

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
theorem stockStartCount_twoThirdsSixtyFourthTuple :
    stockStartCount (2 / 3 : ℝ) 2 = 13 / 9 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The hold-tail loss at the fresh rational tuple. -/
theorem stockHoldTailLoss_twoThirdsSixtyFourthTuple :
    stockHoldTailLoss (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 = 20905 / 43264 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (2/3, 2, 1/64, 4)`. -/
theorem stockHoldLoss_twoThirdsSixtyFourthTuple :
    stockHoldLoss (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 = 103693 / 212992 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at `(γh, ζ, γr, η) = (2/3, 2, 1/64, 4)`. -/
theorem stockUseLoss_twoThirdsSixtyFourthTuple :
    stockUseLoss (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 = 342761 / 692224 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_twoThirdsSixtyFourthTuple (β : ℝ) :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 β =
      23035 * β / (5392036 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_twoThirdsSixtyFourthTuple, stockUseLoss_twoThirdsSixtyFourthTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh boundary tuple belongs to the box `B = 1`, `ρ = 1/64`, `Θ = 2`. -/
theorem twoThirdsSixtyFourthTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 64 : ℝ) 2
      (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box has the exact closed form
`1 / (64 * log 2)`. -/
theorem uniformBoxContractionFactor_twoThirdsSixtyFourthBox :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 = 1 / (64 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hnum : (1 : ℝ) * (1 / 64 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 1 / 16 := by
    norm_num [Real.rpow_two]
  rw [hnum]
  field_simp [hlog]
  ring

/-- On the whole fresh box the uniform contraction factor is below `1/32`. -/
theorem uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 < 1 / 32 := by
  rw [uniformBoxContractionFactor_twoThirdsSixtyFourthBox]
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 64 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  rw [div_lt_iff₀ hden]
  nlinarith

/-- At unit strength the exact pointwise contraction constant lies strictly
between `1/180` and `1/160`. -/
theorem stockOwnContractionConstant_twoThirdsSixtyFourthTuple_unit_window :
    1 / 180 < stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 ∧
      stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 < 1 / 160 := by
  rw [stockOwnContractionConstant_twoThirdsSixtyFourthTuple]
  simp only [mul_one]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hden : 0 < 5392036 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- Every member of the fresh box has pointwise contraction constant strictly
below `1/32`. -/
theorem twoThirdsSixtyFourthBox_stockOwnContractionConstant_lt_thirtysecond
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 32 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond

/-- **Sharpness witness.** No constant at most `1/180` bounds the pointwise
contraction constant uniformly on this box: the boundary member violates it. -/
theorem not_twoThirdsSixtyFourthBox_uniform_bound_180th :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 180 := by
  intro hbound
  have h := hbound (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1
    twoThirdsSixtyFourthTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_twoThirdsSixtyFourthTuple_unit_window.1]

/-- Strict contraction at the fresh tuple has the exact linear strength
threshold `β < 5392036 * log 2 / 23035`. -/
theorem twoThirdsSixtyFourthTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 β < 1 ↔
      β < 5392036 * Real.log 2 / 23035 := by
  rw [stockOwnContractionConstant_twoThirdsSixtyFourthTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 5392036 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 23035)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`368560/1348009` times the uniform box factor. -/
theorem stockOwnContractionConstant_twoThirdsSixtyFourthTuple_ratio :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 =
      (368560 / 1348009) * uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 := by
  rw [stockOwnContractionConstant_twoThirdsSixtyFourthTuple,
    uniformBoxContractionFactor_twoThirdsSixtyFourthBox]
  simp only [mul_one]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The exact gap between the uniform factor and the simultaneous-endpoint
pointwise constant. -/
theorem uniformBoxContractionFactor_sub_twoThirdsSixtyFourthTuple :
    uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 -
        stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 =
      979449 / (86272576 * Real.log 2) := by
  rw [stockOwnContractionConstant_twoThirdsSixtyFourthTuple,
    uniformBoxContractionFactor_twoThirdsSixtyFourthBox]
  simp only [mul_one]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Even with all three endpoints attained simultaneously, the pointwise
constant is strictly below the uniform factor. -/
theorem stockOwnContractionConstant_twoThirdsSixtyFourthTuple_lt_uniformBox :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 <
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 := by
  have hgap := uniformBoxContractionFactor_sub_twoThirdsSixtyFourthTuple
  have hpos : 0 < 979449 / (86272576 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem twoThirdsSixtyFourthTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    twoThirdsSixtyFourthTuple_mem_uniformBox
    (uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.trans
      (by norm_num))

/-- Four steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial
point. -/
theorem dist_stockOwnIterFrom_twoThirdsSixtyFourthBox_lt_millionth_of_four_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- The observable consecutive residual is below one millionth from step four
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_twoThirdsSixtyFourthBox_lt_millionth_of_four_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step four on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_twoThirdsSixtyFourthBox_lt_millionth_of_four_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 64 : ℝ) 2 γh ζ γr η β) (hn : 4 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le.trans
      (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.trans
      (by norm_num)) n
  have hpow : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 64 : ℝ) 2 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsSixtyFourthBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- At the fresh boundary tuple itself, every unit-interval orbit has the
explicit pointwise geometric majorant `(1/160)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_twoThirdsSixtyFourthTuple_unit_le_160th_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 p) (n : ℕ) :
    dist (stockOwnIterFrom (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 x₀ n) p ≤
      (1 / 160 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (2 / 3 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 64 : ℝ)) (η := (4 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_twoThirdsSixtyFourthTuple_unit_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step three on. -/
theorem dist_stockOwnIterFrom_twoThirdsSixtyFourthTuple_lt_millionth_of_three_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 p) (hn : 3 ≤ n) :
    dist (stockOwnIterFrom (2 / 3 : ℝ) 2 (1 / 64 : ℝ) 4 1 x₀ n) p <
      1 / 1000000 := by
  have hbase := dist_stockOwnIterFrom_twoThirdsSixtyFourthTuple_unit_le_160th_pow
    hx₀ hfix n
  have hpow : (1 / 160 : ℝ) ^ n ≤ (1 / 160 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsSixtyFourthCertificates

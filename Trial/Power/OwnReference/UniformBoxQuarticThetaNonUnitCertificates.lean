import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# A quartic-theta uniform box at non-unit strength

This file works out the fresh box `B = 2`, `ρ = 1/32`, `Θ = 4` and its
boundary member `(γh, ζ, γr, η, β) = (1, 1, 1/32, 4, 2)`. Thus all three
scalar endpoints `β = B`, `γr = ρ` and `η / ζ = Θ` are attained simultaneously,
at non-unit strength.

The exact pointwise contraction constant is `495 / (2114 log 2)`, while the
uniform box factor is `1 / (4 log 2)`. Their ratio is exactly `990 / 1057`.
Consequently the uniform factor is strictly non-attained at this boundary
member, but the member is still a sharpness witness against every proposed
uniform bound at most `1/3`: its pointwise constant is strictly above `1/3`.
The whole box has uniform factor below `2/5`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuarticThetaNonUnitCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open scoped Topology NNReal

/-- The start count at the non-unit-strength boundary tuple. -/
theorem stockStartCount_quarticThetaNonUnitTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold loss at `(γh, ζ, γr, η) = (1, 1, 1/32, 4)`. -/
theorem stockHoldLoss_quarticThetaNonUnitTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 32 : ℝ) 4 = 1057 / 16384 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use loss at `(γh, ζ, γr, η) = (1, 1, 1/32, 4)`. -/
theorem stockUseLoss_quarticThetaNonUnitTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 32 : ℝ) 4 = 97 / 1024 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in strength. -/
theorem stockOwnContractionConstant_quarticThetaNonUnitTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 β =
      495 * β / (4228 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_quarticThetaNonUnitTuple, stockUseLoss_quarticThetaNonUnitTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At the non-unit boundary strength `β = 2`, the pointwise constant has the
shorter exact form `495 / (2114 log 2)`. -/
theorem stockOwnContractionConstant_quarticThetaNonUnitTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 =
      495 / (2114 * Real.log 2) := by
  rw [stockOwnContractionConstant_quarticThetaNonUnitTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh boundary tuple belongs to `B = 2`, `ρ = 1/32`, `Θ = 4`. -/
theorem quarticThetaNonUnitTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 32 : ℝ) 4
      (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor on the fresh box is exactly `1 / (4 log 2)`. -/
theorem uniformBoxContractionFactor_quarticThetaNonUnitBox :
    uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 = 1 / (4 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- **Exact endpoint ratio.** At the simultaneous strength, discount and
exponent endpoints, the pointwise constant is `990 / 1057` times the uniform
box factor; in particular the transcendental factor `log 2` cancels. -/
theorem stockOwnContractionConstant_quarticThetaNonUnitTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 =
      (990 / 1057) * uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 := by
  rw [stockOwnContractionConstant_quarticThetaNonUnitTuple_two,
    uniformBoxContractionFactor_quarticThetaNonUnitBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The exact gap between the uniform factor and the boundary pointwise constant. -/
theorem uniformBoxContractionFactor_sub_quarticThetaNonUnitTuple :
    uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 =
        67 / (4228 * Real.log 2) := by
  rw [stockOwnContractionConstant_quarticThetaNonUnitTuple_two,
    uniformBoxContractionFactor_quarticThetaNonUnitBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- **Strict endpoint non-attainment.** Even with `β = B`, `γr = ρ` and
`η / ζ = Θ`, the pointwise constant is strictly below the uniform factor. -/
theorem stockOwnContractionConstant_quarticThetaNonUnitTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 <
      uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 := by
  have hgap := uniformBoxContractionFactor_sub_quarticThetaNonUnitTuple
  have hpos : 0 < 67 / (4228 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- Rational bounds `69/100 < log 2 < 7/10` used by all the windows below. -/
theorem log_two_quarticThetaNonUnit_window :
    (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The uniform box factor lies strictly between `1/3` and `2/5`. -/
theorem uniformBoxContractionFactor_quarticThetaNonUnitBox_window :
    1 / 3 < uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ∧
      uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 < 2 / 5 := by
  rw [uniformBoxContractionFactor_quarticThetaNonUnitBox]
  have hlog := log_two_quarticThetaNonUnit_window
  have hden : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 5)]
    norm_num
    linarith [hlog.1]

/-- At strength two the exact pointwise constant lies strictly between `1/3`
and `17/50`. -/
theorem stockOwnContractionConstant_quarticThetaNonUnitTuple_two_window :
    1 / 3 < stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 < 17 / 50 := by
  rw [stockOwnContractionConstant_quarticThetaNonUnitTuple_two]
  have hlog := log_two_quarticThetaNonUnit_window
  have hden : 0 < 2114 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 50)]
    norm_num
    linarith [hlog.1]

/-- Every member of the fresh non-unit-strength box has pointwise contraction
constant strictly below `2/5`. -/
theorem quarticThetaNonUnitBox_stockOwnContractionConstant_lt_two_fifths
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 2 / 5 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2

/-- **Sharpness witness.** No constant at most `1/3` bounds the pointwise
contraction constant uniformly on this box: the non-unit boundary member
violates every such bound. -/
theorem not_quarticThetaNonUnitBox_uniform_bound_third :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 3 := by
  intro hbound
  have h := hbound 1 1 (1 / 32 : ℝ) 4 2 quarticThetaNonUnitTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_quarticThetaNonUnitTuple_two_window.1]

/-- Strict contraction at the fresh tuple has the exact linear strength
threshold `β < 4228 log 2 / 495`. -/
theorem quarticThetaNonUnitTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 β < 1 ↔
      β < 4228 * Real.log 2 / 495 := by
  rw [stockOwnContractionConstant_quarticThetaNonUnitTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 4228 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 495)]
  constructor <;> intro h <;> nlinarith

/-- The non-unit boundary tuple has exactly one own-reference fixed point. -/
theorem quarticThetaNonUnitTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    quarticThetaNonUnitTuple_mem_uniformBox
    (uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.trans
      (by norm_num : (2 : ℝ) / 5 < 1))

/-- At the non-unit boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(17/50)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_quarticThetaNonUnitTuple_le_17_50_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 x₀ n) p ≤
      (17 / 50 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (4 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_quarticThetaNonUnitTuple_two_window.2.le n)

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_quarticThetaNonUnitBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    (uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.trans
      (by norm_num : (2 : ℝ) / 5 < 1))

/-- Sixteen steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 16 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ≤ 1 :=
    (uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow25 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 ≤
      (2 / 5 : ℝ) ^ 16 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.le 16
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow25) (by norm_num))

/-- The observable consecutive residual is below one millionth from step sixteen
on, uniformly over the fresh non-unit-strength box. -/
theorem dist_stockOwnIterFrom_succ_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 16 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ≤ 1 :=
    (uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow25 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 ≤
      (2 / 5 : ℝ) ^ 16 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.le 16
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow25) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step sixteen on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_quarticThetaNonUnitBox_lt_millionth_of_sixteen_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 32 : ℝ) 4 γh ζ γr η β) (hn : 16 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 < 1 :=
    uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.trans
      (by norm_num)
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox hq1 n
  have hpow : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 :=
    pow_le_pow_of_le_one hq0 hq1.le hn
  have hpow25 : uniformBoxContractionFactor 2 (1 / 32 : ℝ) 4 ^ 16 ≤
      (2 / 5 : ℝ) ^ 16 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_quarticThetaNonUnitBox_window.2.le 16
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow25) (by norm_num))

/-- At the non-unit boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step thirteen on. -/
theorem dist_stockOwnIterFrom_quarticThetaNonUnitTuple_lt_millionth_of_thirteen_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 p) (hn : 13 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 32 : ℝ) 4 2 x₀ n) p <
      1 / 1000000 := by
  have hbase := dist_stockOwnIterFrom_quarticThetaNonUnitTuple_le_17_50_pow
    hx₀ hfix n
  have hpow : (17 / 50 : ℝ) ^ n ≤ (17 / 50 : ℝ) ^ 13 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuarticThetaNonUnitCertificates

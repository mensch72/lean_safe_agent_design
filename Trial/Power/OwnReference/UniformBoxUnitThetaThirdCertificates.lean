import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# Explicit certificates on a fresh unit-theta uniform contraction box

This file works out the box `B = 1`, `ρ = 1/32`, `Θ = 1` and its rational
member `(γh, ζ, γr, η, β) = (1/3, 2, 1/32, 2, 1)`.  The exact pointwise
contraction constant is `β / (1028 * log 2)`.  The uniform box factor is below
`1/32`, giving a four-step millionth certificate on the whole box; at the
rational member the sharper pointwise bound `1/512` gives the certificate
after only three steps.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxUnitThetaThirdCertificates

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
theorem stockStartCount_unitThetaThirdTuple :
    stockStartCount (1 / 3 : ℝ) 2 = 10 / 9 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (1/3, 2, 1/32, 2)`. -/
theorem stockHoldLoss_unitThetaThirdTuple :
    stockHoldLoss (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 = 9509 / 10240 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_one]

/-- The exact full use loss at `(γh, ζ, γr, η) = (1/3, 2, 1/32, 2)`. -/
theorem stockUseLoss_unitThetaThirdTuple :
    stockUseLoss (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 = 4773 / 5120 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_one]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_unitThetaThirdTuple (β : ℝ) :
    stockOwnContractionConstant (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 β =
      β / (1028 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_unitThetaThirdTuple, stockUseLoss_unitThetaThirdTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh rational tuple belongs to the box `B = 1`, `ρ = 1/32`, `Θ = 1`. -/
theorem unitThetaThirdTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 32 : ℝ) 1
      (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- On the whole fresh box the uniform contraction factor is below `1/32`. -/
theorem uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond :
    uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 < 1 / 32 := by
  unfold uniformBoxContractionFactor
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 4 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hnum : (1 : ℝ) * (1 / 32 : ℝ) * (2 : ℝ) ^ (1 : ℝ) = 1 / 16 := by
    rw [Real.rpow_one]
    norm_num
  rw [hnum, div_lt_iff₀ hden]
  linarith

/-- Strict contraction at the fresh tuple has an exact linear strength threshold. -/
theorem unitThetaThird_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 β < 1 ↔
      β < 1028 * Real.log 2 := by
  rw [stockOwnContractionConstant_unitThetaThirdTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 1028 * Real.log 2)]
  simp

/-- At unit strength the exact pointwise contraction constant is below `1/512`,
substantially sharper than the uniform-box majorant. -/
theorem stockOwnContractionConstant_unitThetaThirdTuple_unit_lt_512th :
    stockOwnContractionConstant (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 < 1 / 512 := by
  rw [stockOwnContractionConstant_unitThetaThirdTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 1028 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- The fresh rational tuple has exactly one own-reference fixed point. -/
theorem unitThetaThirdTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    unitThetaThirdTuple_mem_uniformBox
    (uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.trans (by norm_num))

/-- Four steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_unitThetaThirdBox_lt_millionth_of_four_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ≤ 1 :=
    (uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le.trans (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- The observable consecutive residual is below one millionth from step four
on, uniformly over the same fresh box. -/
theorem dist_stockOwnIterFrom_succ_unitThetaThirdBox_lt_millionth_of_four_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 1 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ≤ 1 :=
    (uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le.trans (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step four on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_unitThetaThirdBox_lt_millionth_of_four_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 1 γh ζ γr η β) (hn : 4 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ≤ 1 :=
    (uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le.trans (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.trans (by norm_num)) n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow32 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 ^ 4 ≤
      (1 / 32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_unitThetaThirdBox_lt_thirtysecond.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow32) (by norm_num))

/-- At the fresh rational tuple itself, every unit-interval orbit has the
 Explicit pointwise geometric majorant `(1/512)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_unitThetaThirdTuple_unit_le_512th_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 x₀ n) p ≤
      (1 / 512 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 / 3 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (2 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_unitThetaThirdTuple_unit_lt_512th.le n)

/-- At the fresh rational tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step three on. -/
theorem dist_stockOwnIterFrom_unitThetaThirdTuple_lt_millionth_of_three_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 p) (hn : 3 ≤ n) :
    dist (stockOwnIterFrom (1 / 3 : ℝ) 2 (1 / 32 : ℝ) 2 1 x₀ n) p <
      1 / 1000000 := by
  have hbase := dist_stockOwnIterFrom_unitThetaThirdTuple_unit_le_512th_pow hx₀ hfix n
  have hpow : (1 / 512 : ℝ) ^ n ≤ (1 / 512 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxUnitThetaThirdCertificates

import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# Explicit certificates on a quadratic-theta uniform contraction box

The merged explicit uniform boxes have exponent bound `Θ = 1`.  This file
works out the fresh box `B = 1`, `ρ = 1/32`, `Θ = 2` and the rational member
`(γh, ζ, γr, η, β) = (1/2, 2, 1/32, 4, 1)`.  Besides exact loss and
contraction evaluations at that member, it gives finite-time distance,
observable-residual and endpoint-envelope certificates over the whole box.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuadraticThetaCertificates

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
theorem stockStartCount_quadraticThetaBoxTuple :
    stockStartCount (1 / 2 : ℝ) 2 = 5 / 4 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (1/2, 2, 1/32, 4)`. -/
theorem stockHoldLoss_quadraticThetaBoxTuple :
    stockHoldLoss (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 = 67609 / 102400 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at `(γh, ζ, γr, η) = (1/2, 2, 1/32, 4)`. -/
theorem stockUseLoss_quadraticThetaBoxTuple :
    stockUseLoss (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 = 17209 / 25600 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_quadraticThetaBoxTuple (β : ℝ) :
    stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 β =
      1227 * β / (270436 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_quadraticThetaBoxTuple, stockUseLoss_quadraticThetaBoxTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh rational tuple belongs to the box `B = 1`, `ρ = 1/32`, `Θ = 2`. -/
theorem quadraticThetaBoxTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 32 : ℝ) 2
      (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- On the whole quadratic-theta box the uniform contraction factor is below
`1/16`. -/
theorem uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth :
    uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 < 1 / 16 := by
  unfold uniformBoxContractionFactor
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 4 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hnum : (1 : ℝ) * (1 / 32 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 1 / 8 := by
    norm_num [Real.rpow_two]
  rw [hnum, div_lt_iff₀ hden]
  nlinarith

/-- At unit strength the exact pointwise contraction constant at the fresh
rational tuple is below `1/64`, sharper than the uniform-box majorant. -/
theorem stockOwnContractionConstant_quadraticThetaBoxTuple_unit_lt_sixtyfourth :
    stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 < 1 / 64 := by
  rw [stockOwnContractionConstant_quadraticThetaBoxTuple]
  simp only [mul_one]
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 270436 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  rw [div_lt_iff₀ hden]
  nlinarith

/-- The fresh rational tuple has exactly one own-reference fixed point. -/
theorem quadraticThetaBoxTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    quadraticThetaBoxTuple_mem_uniformBox
    (uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.trans (by norm_num))

/-- Five steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the quadratic-theta box and every unit-interval
initial point. -/
theorem dist_stockOwnIterFrom_quadraticThetaBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le.trans (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- The observable consecutive residual is below one millionth from step five
on, uniformly over the same quadratic-theta box. -/
theorem dist_stockOwnIterFrom_succ_quadraticThetaBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le.trans (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step five on,
uniformly over the quadratic-theta box. -/
theorem stockOwnIterOne_sub_half_quadraticThetaBox_lt_millionth_of_five_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 2 γh ζ γr η β) (hn : 5 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le.trans (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.trans (by norm_num)) n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0 uniformBoxContractionFactor_quadraticThetaBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- At the fresh rational tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step four on. -/
theorem dist_stockOwnIterFrom_quadraticThetaBoxTuple_lt_millionth_of_four_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 p) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 x₀ n) p <
      1 / 1000000 := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK1 : stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 ≤ 1 :=
    (stockOwnContractionConstant_quadraticThetaBoxTuple_unit_lt_sixtyfourth.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 / 2 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (4 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  have hpow : stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 ^ n ≤
      stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 ^ 4 :=
    pow_le_pow_of_le_one hK0 hK1 hn
  have hpow64 : stockOwnContractionConstant (1 / 2 : ℝ) 2 (1 / 32 : ℝ) 4 1 ^ 4 ≤
      (1 / 64 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hK0 stockOwnContractionConstant_quadraticThetaBoxTuple_unit_lt_sixtyfourth.le 4
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow64) (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuadraticThetaCertificates

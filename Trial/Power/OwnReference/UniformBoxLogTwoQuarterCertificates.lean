import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnLimit
import Trial.Power.OwnReference.OwnReferencePlateauAudit

/-!
# A rational own-reference trajectory on a uniform contraction box

At `(γh, ζ, γr, η) = (1/4, 2, 1/32, 2)` and strength `β = log 2`,
the whole unit interval lies in the middle reference regime.  The exponentials
in the own-reference update therefore cancel, leaving the rational map
`T x = 35904 / (69794 - 81 * x)`.  We compute its first three iterates from
zero and quantify how much smaller its pointwise contraction constant is than
the factor for the uniform box `B = 1`, `ρ = 1/32`, `Θ = 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoQuarterCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.PlateauAudit
open scoped Topology NNReal

/-- The start count at the rational parameter tuple. -/
theorem stockStartCount_logTwoQuarterTuple :
    stockStartCount (1 / 4 : ℝ) 2 = 17 / 16 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The hold-tail loss at the rational parameter tuple. -/
theorem stockHoldTailLoss_logTwoQuarterTuple :
    stockHoldTailLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 = 1041 / 1088 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_one]

/-- The use-tail loss at the rational parameter tuple. -/
theorem stockUseTailLoss_logTwoQuarterTuple :
    stockUseTailLoss (1 / 32 : ℝ) = 33 / 32 := by
  norm_num [stockUseTailLoss]

/-- The full hold loss at the rational parameter tuple. -/
theorem stockHoldLoss_logTwoQuarterTuple :
    stockHoldLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 = 33809 / 34816 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_one]

/-- The full use loss at the rational parameter tuple. -/
theorem stockUseLoss_logTwoQuarterTuple :
    stockUseLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 = 16945 / 17408 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_one]

/-- The mixed own loss is affine with rational coefficients. -/
theorem stockOwnLoss_logTwoQuarterTuple (x : ℝ) :
    stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x =
      (33890 - 81 * x) / 34816 := by
  rw [stockOwnLoss, stockHoldLoss_logTwoQuarterTuple,
    stockUseLoss_logTwoQuarterTuple]
  ring

/-- Every point of the unit interval is strictly between the use and hold
continuation powers at this tuple. -/
theorem stockOwnRef_logTwoQuarterTuple_middle {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    stockUseAfter (1 / 32 : ℝ) < stockOwnRef (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x ∧
      stockOwnRef (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x <
        stockHoldAfter (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 := by
  have hnum : 0 < 33890 - 81 * x := by nlinarith [hx.2]
  have hL : 0 < stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x := by
    rw [stockOwnLoss_logTwoQuarterTuple]
    positivity
  have hT : 0 < stockHoldTailLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 := by
    rw [stockHoldTailLoss_logTwoQuarterTuple]
    norm_num
  have hU : 0 < stockUseTailLoss (1 / 32 : ℝ) := by
    rw [stockUseTailLoss_logTwoQuarterTuple]
    norm_num
  constructor
  · rw [stockUseAfter_lt_stockOwnRef_iff hL hU,
      stockOwnLoss_logTwoQuarterTuple, stockUseTailLoss_logTwoQuarterTuple]
    norm_num [div_lt_iff₀]
    nlinarith [hx.1]
  · rw [stockOwnRef_lt_stockHoldAfter_iff hL hT,
      stockOwnLoss_logTwoQuarterTuple, stockHoldTailLoss_logTwoQuarterTuple]
    norm_num [div_lt_iff₀]
    nlinarith [hx.2]

/-- At strength `log 2`, the own-reference update is the explicit rational
function `35904 / (69794 - 81x)` throughout the unit interval. -/
theorem stockOwnNext_logTwoQuarterTuple {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    stockOwnNext (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) x =
      35904 / (69794 - 81 * x) := by
  have hnum : 0 < 33890 - 81 * x := by nlinarith [hx.2]
  have hL : 0 < stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x := by
    rw [stockOwnLoss_logTwoQuarterTuple]
    positivity
  have hU : 0 < stockUseTailLoss (1 / 32 : ℝ) := by
    rw [stockUseTailLoss_logTwoQuarterTuple]
    norm_num
  have hmiddle := stockOwnRef_logTwoQuarterTuple_middle hx
  have hΔ : stockOwnDelta (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x =
      Real.logb 2 (stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x /
        stockUseTailLoss (1 / 32 : ℝ)) := by
    rw [stockOwnDelta_eq_of_between hmiddle.1.le hmiddle.2.le]
    unfold stockOwnRef stockUseAfter
    rw [Real.logb_div hL.ne' hU.ne']
    ring
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hβlog : Real.log 2 *
      Real.logb 2 (stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x /
        stockUseTailLoss (1 / 32 : ℝ)) =
      Real.log (stockOwnLoss (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 x /
        stockUseTailLoss (1 / 32 : ℝ)) := by
    unfold Real.logb
    field_simp [hlog2]
  rw [stockOwnNext_eq_exp, hΔ, hβlog, Real.exp_log (div_pos hL hU),
    stockOwnLoss_logTwoQuarterTuple, stockUseTailLoss_logTwoQuarterTuple]
  have hden : 0 < 69794 - 81 * x := by nlinarith [hx.2]
  have hsum : 0 < (33 : ℝ) / 32 + (33890 - 81 * x) / 34816 := by positivity
  field_simp [hden.ne', hsum.ne']
  ring

/-- The first iterate from zero is rational. -/
theorem stockOwnIterFrom_logTwoQuarterTuple_zero_one :
    stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 1 =
      17952 / 34897 := by
  change stockOwnNext (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 = _
  rw [stockOwnNext_logTwoQuarterTuple (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
  norm_num

/-- The second iterate from zero is rational. -/
theorem stockOwnIterFrom_logTwoQuarterTuple_zero_two :
    stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 2 =
      626470944 / 1217073553 := by
  change stockOwnNext (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2)
    (stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 1) = _
  rw [stockOwnIterFrom_logTwoQuarterTuple_zero_one]
  rw [stockOwnNext_logTwoQuarterTuple
    (by norm_num : (17952 / 34897 : ℝ) ∈ Icc 0 1)]
  norm_num

/-- The third iterate from zero is rational. -/
theorem stockOwnIterFrom_logTwoQuarterTuple_zero_three :
    stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 3 =
      21848904423456 / 42446843705809 := by
  change stockOwnNext (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2)
    (stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 2) = _
  rw [stockOwnIterFrom_logTwoQuarterTuple_zero_two]
  rw [stockOwnNext_logTwoQuarterTuple
    (by norm_num : (626470944 / 1217073553 : ℝ) ∈ Icc 0 1)]
  norm_num

/-- The computed trajectory is strictly increasing through its first three
steps. -/
theorem stockOwnIterFrom_logTwoQuarterTuple_zero_strict :
    (0 : ℝ) < stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 1 ∧
    stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 1 <
      stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 2 ∧
    stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 2 <
      stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) 0 3 := by
  rw [stockOwnIterFrom_logTwoQuarterTuple_zero_one,
    stockOwnIterFrom_logTwoQuarterTuple_zero_two,
    stockOwnIterFrom_logTwoQuarterTuple_zero_three]
  norm_num

/-- The log-two-strength tuple belongs to the uniform box with `B = 1`,
`ρ = 1/32` and `Θ = 1`. -/
theorem logTwoQuarterTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 32 : ℝ) 1
      (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, (Real.log_pos (by norm_num)).le, ?_⟩
  linarith [Real.log_two_lt_d9]

/-- The pointwise contraction constant at strength `log 2` is rational. -/
theorem stockOwnContractionConstant_logTwoQuarterTuple :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) =
      81 / 135236 := by
  unfold stockOwnContractionConstant
  rw [stockUseLoss_logTwoQuarterTuple, stockHoldLoss_logTwoQuarterTuple]
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [hlog2]
  ring

/-- The uniform-box factor on `B = 1`, `ρ = 1/32`, `Θ = 1`. -/
theorem uniformBoxContractionFactor_logTwoQuarterBox :
    uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 =
      1 / (64 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  rw [Real.rpow_one]
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  field_simp [hlog2]
  ring

/-- **Sharpness witness:** the uniform-box factor is more than thirty-two
times the actual pointwise contraction constant at this tuple. -/
theorem thirtyTwo_mul_logTwoQuarterContraction_lt_uniformBox :
    32 * stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 (Real.log 2) <
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 1 := by
  rw [stockOwnContractionConstant_logTwoQuarterTuple,
    uniformBoxContractionFactor_logTwoQuarterBox]
  rw [show 32 * (81 / 135236 : ℝ) = 648 / 33809 by norm_num]
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 33809)
    (by positivity : (0 : ℝ) < 64 * Real.log 2)]
  nlinarith [Real.log_two_lt_d9]

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoQuarterCertificates

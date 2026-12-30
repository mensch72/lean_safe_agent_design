import Trial.Power.OwnReference.StockOwnIntermediateExample
import Trial.Power.OwnReference.StockOwnSmallBeta

/-!
# Sharpness calculations for the explicit three-fixed-point example

The full losses in the explicit intermediate-regime example are rational.  We
compute the universal and softened small-strength criteria exactly and combine
their failure with the proved nonuniqueness of the fixed point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.IntermediateSharpness

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta

/-- The full hold loss in the explicit three-fixed-point example. -/
theorem stockHoldLoss_intermediate_example :
    stockHoldLoss 3 1 (9 / 5) 3 = 359 / 800 := by
  have h := stockOwnLoss_intermediate_example (1 : ℝ)
  norm_num [stockOwnLoss] at h
  norm_num at h ⊢
  linarith

/-- The full use loss in the explicit three-fixed-point example. -/
theorem stockUseLoss_intermediate_example :
    stockUseLoss 3 1 (9 / 5) 3 = 8089 / 1600 := by
  have h := stockOwnLoss_intermediate_example (0 : ℝ)
  norm_num [stockOwnLoss] at h
  norm_num at h ⊢
  linarith

/-- The full loss gap in the explicit three-fixed-point example. -/
theorem stockLossGap_intermediate_example :
    stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3 = 7371 / 1600 := by
  rw [stockUseLoss_intermediate_example, stockHoldLoss_intermediate_example]
  norm_num

/-- The loss-gap/hold-loss ratio in the explicit three-fixed-point example. -/
theorem stockLossRatio_intermediate_example :
    (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) /
      stockHoldLoss 3 1 (9 / 5) 3 = 7371 / 718 := by
  rw [stockLossGap_intermediate_example, stockHoldLoss_intermediate_example]
  norm_num

/-- The soft probability in the small-strength criterion is the rational soft
benchmark already computed for this example. -/
theorem stockOwnSoftProb_intermediate_example :
    stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2) = 16384 / 16505 := by
  calc
    stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2) =
        SoftComparison.stockSoftBenchmark (2 * Real.log 2)
          (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5)) :=
      (SoftComparison.stockSoftBenchmark_eq (2 * Real.log 2)
        (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5))).symm
    _ = 16384 / 16505 := stockSoftBenchmark_intermediate_example

/-- The loss denominator in the softened small-strength criterion. -/
theorem stockSoftLoss_intermediate_example :
    stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2) *
        stockHoldLoss 3 1 (9 / 5) 3 +
      (1 - stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2)) *
        stockUseLoss 3 1 (9 / 5) 3 = 12742481 / 26408000 := by
  rw [stockOwnSoftProb_intermediate_example, stockHoldLoss_intermediate_example,
    stockUseLoss_intermediate_example]
  norm_num

/-- At `β = 2 log 2`, the ratio form of the universal small-strength left side
is exactly `(7371 / 359) * log 2`. -/
theorem smallBetaRatio_left_intermediate_example :
    (2 * Real.log 2) *
      ((stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) /
        stockHoldLoss 3 1 (9 / 5) 3) = (7371 / 359) * Real.log 2 := by
  rw [stockLossRatio_intermediate_example]
  ring

/-- The universal small-strength criterion fails in the explicit
three-fixed-point example, in its ratio form `β (U-H) / H ≤ 4 log 2`. -/
theorem smallBetaRatio_criterion_fails_intermediate_example :
    ¬ (2 * Real.log 2) *
      ((stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) /
        stockHoldLoss 3 1 (9 / 5) 3) ≤ 4 * Real.log 2 := by
  rw [smallBetaRatio_left_intermediate_example]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith

/-- The universal small-strength criterion also fails in the unnormalised form
used by `stockOwnFixedPoint_unique_of_small_beta`. -/
theorem smallBeta_criterion_fails_intermediate_example :
    ¬ (2 * Real.log 2) *
      (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) ≤
        4 * Real.log 2 * stockHoldLoss 3 1 (9 / 5) 3 := by
  rw [stockUseLoss_intermediate_example, stockHoldLoss_intermediate_example]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith

/-- The softened small-strength criterion fails as well in the explicit
three-fixed-point example. -/
theorem smallBetaSoft_criterion_fails_intermediate_example :
    ¬ (2 * Real.log 2) *
      (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) ≤
        4 * Real.log 2 *
          (stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2) *
            stockHoldLoss 3 1 (9 / 5) 3 +
          (1 - stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2)) *
            stockUseLoss 3 1 (9 / 5) 3) := by
  rw [stockSoftLoss_intermediate_example, stockUseLoss_intermediate_example,
    stockHoldLoss_intermediate_example]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith

/-- For the fixed parameters of the explicit example, the ratio-form universal
criterion holds exactly up to the strength `(2872 / 7371) * log 2`. -/
theorem smallBetaRatio_criterion_iff_intermediate_example {β : ℝ} :
    β * ((stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) /
      stockHoldLoss 3 1 (9 / 5) 3) ≤ 4 * Real.log 2 ↔
        β ≤ (2872 / 7371) * Real.log 2 := by
  rw [stockLossRatio_intermediate_example]
  have h7371 : (0 : ℝ) < 7371 := by norm_num
  rw [show (2872 / 7371 : ℝ) * Real.log 2 =
    (2872 * Real.log 2) / 7371 by ring, le_div_iff₀ h7371]
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 718 by norm_num)
    convert h' using 1 <;> ring
  · intro h
    have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 / 718 by norm_num)
    convert h' using 1 <;> ring

/-- The strength in the three-fixed-point example lies strictly above the exact
universal-criterion threshold for these parameters. -/
theorem smallBetaThreshold_lt_intermediate_example :
    (2872 / 7371) * Real.log 2 < 2 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith

/-- The explicit example does not have a unique own-reference fixed point. -/
theorem not_existsUnique_stockOwnFixedPoint_intermediate_example :
    ¬ ∃! x : ℝ, stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x := by
  rintro ⟨w, hw, hunique⟩
  obtain ⟨x, y, z, hx, hy, hz, hxhalf, hxu, hylo, hyu, hzlo, hzu⟩ :=
    exists_three_stockOwnFixedPoint_intermediate_example
  have hxy : x ≠ y := by linarith
  apply hxy
  exact (hunique x hx).trans (hunique y hy).symm

/-- Any relaxation of the loss-ratio inequality whose constant is at least the
exact value in this example is satisfied here, despite nonuniqueness. -/
theorem relaxed_smallBeta_criterion_holds_and_not_unique_intermediate_example {C : ℝ}
    (hC : (7371 / 359) * Real.log 2 ≤ C) :
    (2 * Real.log 2) *
        (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) ≤
      C * stockHoldLoss 3 1 (9 / 5) 3 ∧
    (¬ ∃! x : ℝ, stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x) := by
  have hH : 0 < stockHoldLoss 3 1 (9 / 5) 3 := by
    rw [stockHoldLoss_intermediate_example]
    norm_num
  have h := mul_le_mul_of_nonneg_right hC hH.le
  constructor
  · rw [stockHoldLoss_intermediate_example] at h
    rw [stockHoldLoss_intermediate_example, stockUseLoss_intermediate_example]
    convert h using 1
    ring
  · exact not_existsUnique_stockOwnFixedPoint_intermediate_example

/-- **A concrete sharpness witness.**  Both small-strength sufficient criteria
fail at the explicit parameters, where uniqueness itself is false. -/
theorem intermediate_example_beyond_smallBeta_criteria :
    (¬ (2 * Real.log 2) *
      (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) ≤
        4 * Real.log 2 * stockHoldLoss 3 1 (9 / 5) 3) ∧
    (¬ (2 * Real.log 2) *
      (stockUseLoss 3 1 (9 / 5) 3 - stockHoldLoss 3 1 (9 / 5) 3) ≤
        4 * Real.log 2 *
          (stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2) *
            stockHoldLoss 3 1 (9 / 5) 3 +
          (1 - stockOwnSoftProb 3 1 (9 / 5) 3 (2 * Real.log 2)) *
            stockUseLoss 3 1 (9 / 5) 3)) ∧
    (¬ ∃! x : ℝ, stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x) :=
  ⟨smallBeta_criterion_fails_intermediate_example,
    smallBetaSoft_criterion_fails_intermediate_example,
    not_existsUnique_stockOwnFixedPoint_intermediate_example⟩

end SafeAgents.StockChain.OwnFixedPoint.IntermediateSharpness

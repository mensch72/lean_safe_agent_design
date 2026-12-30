import Trial.Power.OwnReference.StockOwnExactThreshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A concrete strict improvement from the soft loss denominator

The uniform loss criterion and the soft-denominator criterion are compared in
the explicit slice `γh = ζ = γr = η = 1`, at strength `β = log 65`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SoftThreshold

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta

/-- The hold loss in the concrete slice is `3/2`. -/
theorem holdLoss_concrete : stockHoldLoss 1 1 1 1 = 3 / 2 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The use loss in the concrete slice is `5/2`. -/
theorem useLoss_concrete : stockUseLoss 1 1 1 1 = 5 / 2 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The hold continuation power in the concrete slice is zero. -/
theorem holdAfter_concrete : stockHoldAfter 1 1 1 1 = 0 := by
  norm_num [stockHoldAfter, stockHoldTailLoss, stockStartCount, Real.logb,
    Real.rpow_neg_one]

/-- The use continuation power in the concrete slice is `-1`. -/
theorem useAfter_concrete : stockUseAfter 1 = -1 := by
  norm_num [stockUseAfter, stockUseTailLoss, Real.logb]

/-- The soft probability at strength `log 65` is exactly `65/66`. -/
theorem softProb_concrete :
    stockOwnSoftProb 1 1 1 1 (Real.log 65) = 65 / 66 := by
  unfold stockOwnSoftProb
  rw [holdAfter_concrete, useAfter_concrete]
  have hlog : 0 < (65 : ℝ) := by norm_num
  rw [show -((Real.log 65) * (0 - -1)) = -(Real.log 65) by ring,
    Real.exp_neg, Real.exp_log hlog]
  norm_num

/-- The natural logarithm of `64` is six times the logarithm of two. -/
theorem log64_eq : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  norm_num

/-- The universal loss criterion fails at `β = log 65` in the concrete slice. -/
theorem universal_criterion_fails_log65 :
    ¬ (Real.log 65 * (stockUseLoss 1 1 1 1 - stockHoldLoss 1 1 1 1) ≤
      4 * Real.log 2 * stockHoldLoss 1 1 1 1) := by
  rw [holdLoss_concrete, useLoss_concrete]
  have hlt : Real.log 64 < Real.log 65 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [log64_eq] at hlt
  norm_num at hlt ⊢
  linarith

/-- An elementary upper bound for `log 65`, using `log(65/64) ≤ 1/64`. -/
theorem log65_le : Real.log 65 ≤ 6 * Real.log 2 + 1 / 64 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (65 / 64 : ℝ) by norm_num)
  rw [Real.log_div (by norm_num : (65 : ℝ) ≠ 0) (by norm_num : (64 : ℝ) ≠ 0),
    log64_eq] at h
  norm_num at h ⊢
  linarith

/-- The soft-denominator criterion holds at `β = log 65` in the concrete slice. -/
theorem soft_criterion_holds_log65 :
    Real.log 65 * (stockUseLoss 1 1 1 1 - stockHoldLoss 1 1 1 1) ≤
      4 * Real.log 2 *
        (stockOwnSoftProb 1 1 1 1 (Real.log 65) * stockHoldLoss 1 1 1 1 +
          (1 - stockOwnSoftProb 1 1 1 1 (Real.log 65)) * stockUseLoss 1 1 1 1) := by
  rw [holdLoss_concrete, useLoss_concrete, softProb_concrete]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h := log65_le
  norm_num at h ⊢
  linarith

/-- The soft criterion gives existence and uniqueness in a regime where the
universal loss criterion is false. -/
theorem existsUnique_concrete_log65 :
    ∃! x : ℝ, stockOwnFixedPoint 1 1 1 1 (Real.log 65) x := by
  obtain ⟨x, hx, -, -⟩ := exists_stockOwnFixedPoint
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : (0 : ℝ) ≤ Real.log 65)
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact stockOwnFixedPoint_unique_of_small_beta_soft
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    soft_criterion_holds_log65 hy hx

end SafeAgents.StockChain.OwnFixedPoint.SoftThreshold

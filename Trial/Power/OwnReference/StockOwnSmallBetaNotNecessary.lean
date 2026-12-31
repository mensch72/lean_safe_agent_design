import Trial.Power.OwnReference.StockOwnSmallBeta
import Trial.Power.OwnReference.StockOwnSoftComparison

/-!
# The small-strength uniqueness criteria are not necessary

In the rational-loss slice `γh = ζ = η = 1`, `γr = 2`, the own-reference
fixed point is `1/2` at every nonnegative strength.  At strength
`10 * log 2`, both explicit small-strength sufficient criteria fail.  Thus
neither criterion is necessary for uniqueness.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SmallBetaNotNecessary

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open Set

/-- The full hold loss in the rational-loss slice used for the counterexample. -/
theorem stockHoldLoss_unique_half_slice : stockHoldLoss 1 1 2 1 = 7 / 2 := by
  have h := stockOwnLoss_unique_half_numeric_example (1 : ℝ)
  norm_num [stockOwnLoss] at h
  exact h

/-- The full use loss in the rational-loss slice used for the counterexample. -/
theorem stockUseLoss_unique_half_slice : stockUseLoss 1 1 2 1 = 13 / 2 := by
  have h := stockOwnLoss_unique_half_numeric_example (0 : ℝ)
  norm_num [stockOwnLoss] at h
  exact h

/-- In the rational-loss slice, `1/2` is the unique own-reference fixed point
at **every** nonnegative strength, without any small-strength hypothesis. -/
theorem stockOwnFixedPoint_half_unique_unique_half_slice {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnFixedPoint 1 1 2 1 β (1 / 2) ∧
      ∀ y : ℝ, stockOwnFixedPoint 1 1 2 1 β y → y = 1 / 2 := by
  have hγh : (0 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) < 1 / 1 := by norm_num
  have hγr : (0 : ℝ) < 2 := by norm_num
  have href_of_three_le {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
      (hthree : 3 ≤ stockOwnLoss 1 1 2 1 z) :
      stockOwnRef 1 1 2 1 z ≤ stockUseAfter 2 := by
    have hL : 0 < stockOwnLoss 1 1 2 1 z :=
      stockOwnLoss_pos_of_mem_Icc (by norm_num) (by norm_num) hz
    have hU : 0 < stockUseTailLoss 2 := stockUseTailLoss_pos (by norm_num)
    unfold stockOwnRef stockUseAfter
    rw [neg_le_neg_iff, Real.logb_le_logb (by norm_num) hU hL]
    rw [stockUseTailLoss_unique_half_numeric_example]
    exact hthree
  let p := stockSoftBenchmark β (stockHoldAfter 1 1 2 1) (stockUseAfter 2)
  have hp_pos : 0 < p := stockSoftBenchmark_pos _ _ _
  have hp_lt_one : p < 1 := stockSoftBenchmark_lt_one _ _ _
  have hp_condition : stockOwnRef 1 1 2 1 p ≤ stockUseAfter 2 := by
    apply href_of_three_le ⟨hp_pos.le, hp_lt_one.le⟩
    rw [stockOwnLoss_unique_half_numeric_example]
    nlinarith
  exact stockOwnFixedPoint_half_unique_of_soft_ref_le_use
    hγh hθ hγr hβ hp_condition

/-- Existence and uniqueness in the rational-loss slice at every nonnegative
strength. -/
theorem existsUnique_stockOwnFixedPoint_unique_half_slice {β : ℝ} (hβ : 0 ≤ β) :
    ∃! x : ℝ, stockOwnFixedPoint 1 1 2 1 β x := by
  obtain ⟨hhalf, hunique⟩ := stockOwnFixedPoint_half_unique_unique_half_slice hβ
  exact ⟨1 / 2, hhalf, fun _ hy => hunique _ hy⟩

/-- The universal small-strength criterion fails at strength `10 * log 2`
in the rational-loss slice. -/
theorem smallBeta_criterion_fails_unique_half_slice_ten_log_two :
    ¬ (10 * Real.log 2) *
      (stockUseLoss 1 1 2 1 - stockHoldLoss 1 1 2 1) ≤
        4 * Real.log 2 * stockHoldLoss 1 1 2 1 := by
  rw [stockUseLoss_unique_half_slice, stockHoldLoss_unique_half_slice]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  nlinarith

/-- The soft-denominator small-strength criterion also fails at strength
`10 * log 2` in the same slice. -/
theorem smallBetaSoft_criterion_fails_unique_half_slice_ten_log_two :
    ¬ (10 * Real.log 2) *
      (stockUseLoss 1 1 2 1 - stockHoldLoss 1 1 2 1) ≤
        4 * Real.log 2 *
          (stockOwnSoftProb 1 1 2 1 (10 * Real.log 2) *
            stockHoldLoss 1 1 2 1 +
          (1 - stockOwnSoftProb 1 1 2 1 (10 * Real.log 2)) *
            stockUseLoss 1 1 2 1) := by
  rw [stockUseLoss_unique_half_slice, stockHoldLoss_unique_half_slice]
  intro h
  let p := stockOwnSoftProb 1 1 2 1 (10 * Real.log 2)
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    exact ⟨(stockOwnSoftProb_pos_lt_one 1 1 2 1 (10 * Real.log 2)).1.le,
      (stockOwnSoftProb_pos_lt_one 1 1 2 1 (10 * Real.log 2)).2.le⟩
  have hden : p * (7 / 2 : ℝ) + (1 - p) * (13 / 2 : ℝ) ≤ 13 / 2 := by
    dsimp [p]
    nlinarith [hp.1]
  have hbound := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 4 * Real.log 2 by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp [p] at hbound
  norm_num at h ⊢
  nlinarith

/-- **The small-strength criteria are sufficient but not necessary.**  At
`γh = ζ = η = 1`, `γr = 2` and `β = 10 * log 2`, the own-reference fixed point
exists and is unique, while both explicit small-strength criteria fail. -/
theorem smallBeta_criteria_not_necessary_unique_half_slice :
    (∃! x : ℝ, stockOwnFixedPoint 1 1 2 1 (10 * Real.log 2) x) ∧
    (¬ (10 * Real.log 2) *
      (stockUseLoss 1 1 2 1 - stockHoldLoss 1 1 2 1) ≤
        4 * Real.log 2 * stockHoldLoss 1 1 2 1) ∧
    (¬ (10 * Real.log 2) *
      (stockUseLoss 1 1 2 1 - stockHoldLoss 1 1 2 1) ≤
        4 * Real.log 2 *
          (stockOwnSoftProb 1 1 2 1 (10 * Real.log 2) *
            stockHoldLoss 1 1 2 1 +
          (1 - stockOwnSoftProb 1 1 2 1 (10 * Real.log 2)) *
            stockUseLoss 1 1 2 1)) := by
  refine ⟨existsUnique_stockOwnFixedPoint_unique_half_slice (by positivity),
    smallBeta_criterion_fails_unique_half_slice_ten_log_two,
    smallBetaSoft_criterion_fails_unique_half_slice_ten_log_two⟩

end SafeAgents.StockChain.OwnFixedPoint.SmallBetaNotNecessary

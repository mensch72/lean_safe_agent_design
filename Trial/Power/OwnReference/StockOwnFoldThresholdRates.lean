import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaries

/-!
# Ratio forms of the own-reference fold thresholds

The two explicit fold thresholds depend on the two pure losses only through
their ratio `q = stockHoldLoss / stockUseLoss`: they are the Mobius functions
`log 2 * (1 + sqrt q) / (1 - sqrt q)` and `log 2 * (1 - sqrt q) / (1 + sqrt q)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdContinuity
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries

variable {γh ζ γr η β x : ℝ}

/-! ## Ratio form of the thresholds -/

/-- The pure hold-to-use loss ratio. -/
noncomputable def stockOwnLossRatio (γh ζ γr η : ℝ) : ℝ :=
  stockHoldLoss γh ζ γr η / stockUseLoss γh ζ γr η

/-- Algebraic ratio form of the upper Möbius expression. -/
lemma foldUpperRatio_eq_sqrt_ratio {H U : ℝ} (hU : 0 < U) (hH : 0 ≤ H) :
    (Real.sqrt U + Real.sqrt H) / (Real.sqrt U - Real.sqrt H) =
      (1 + Real.sqrt (H / U)) / (1 - Real.sqrt (H / U)) := by
  have hsqrt : Real.sqrt (H / U) = Real.sqrt H / Real.sqrt U :=
    Real.sqrt_div hH U
  rw [hsqrt]
  have hUs : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
  field_simp [hUs]

/-- Algebraic ratio form of the lower Möbius expression. -/
lemma foldLowerRatio_eq_sqrt_ratio {H U : ℝ} (hU : 0 < U) (hH : 0 ≤ H) :
    (Real.sqrt U - Real.sqrt H) / (Real.sqrt U + Real.sqrt H) =
      (1 - Real.sqrt (H / U)) / (1 + Real.sqrt (H / U)) := by
  have hsqrt : Real.sqrt (H / U) = Real.sqrt H / Real.sqrt U :=
    Real.sqrt_div hH U
  rw [hsqrt]
  have hUs : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
  field_simp [hUs]

/-- The upper fold threshold is the upper Möbius function of the square root of
the loss ratio. -/
theorem stockOwnFoldStrengthThreshold_eq_lossRatio
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η) :
    stockOwnFoldStrengthThreshold γh ζ γr η =
      Real.log 2 * (1 + Real.sqrt (stockOwnLossRatio γh ζ γr η)) /
        (1 - Real.sqrt (stockOwnLossRatio γh ζ γr η)) := by
  unfold stockOwnFoldStrengthThreshold stockOwnLossRatio
  rw [show Real.log 2 * (Real.sqrt (stockUseLoss γh ζ γr η) +
      Real.sqrt (stockHoldLoss γh ζ γr η)) /
      (Real.sqrt (stockUseLoss γh ζ γr η) -
        Real.sqrt (stockHoldLoss γh ζ γr η)) =
      Real.log 2 * ((Real.sqrt (stockUseLoss γh ζ γr η) +
        Real.sqrt (stockHoldLoss γh ζ γr η)) /
        (Real.sqrt (stockUseLoss γh ζ γr η) -
          Real.sqrt (stockHoldLoss γh ζ γr η))) by ring]
  rw [foldUpperRatio_eq_sqrt_ratio hU hH]
  ring

/-- The lower fold threshold is the lower Möbius function of the square root of
the loss ratio. -/
theorem stockOwnFoldLowerStrengthThreshold_eq_lossRatio
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η =
      Real.log 2 * (1 - Real.sqrt (stockOwnLossRatio γh ζ γr η)) /
        (1 + Real.sqrt (stockOwnLossRatio γh ζ γr η)) := by
  unfold stockOwnFoldLowerStrengthThreshold stockOwnLossRatio
  rw [show Real.log 2 * (Real.sqrt (stockUseLoss γh ζ γr η) -
      Real.sqrt (stockHoldLoss γh ζ γr η)) /
      (Real.sqrt (stockUseLoss γh ζ γr η) +
        Real.sqrt (stockHoldLoss γh ζ γr η)) =
      Real.log 2 * ((Real.sqrt (stockUseLoss γh ζ γr η) -
        Real.sqrt (stockHoldLoss γh ζ γr η)) /
        (Real.sqrt (stockUseLoss γh ζ γr η) +
          Real.sqrt (stockHoldLoss γh ζ γr η))) by ring]
  rw [foldLowerRatio_eq_sqrt_ratio hU hH]
  ring

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

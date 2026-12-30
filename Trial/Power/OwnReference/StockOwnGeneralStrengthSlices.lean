import Trial.Power.OwnReference.MonotoneParameterProjection
import Trial.Power.OwnReference.StockOwnEtaZetaGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnGammahGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnComparativeStatics
import Trial.Power.OwnReference.StockOwnCrossing

/-!
# General-strength parameter slices in `η`, `ζ` and `γh`

Monotonicity of the own-reference map in the three human-stock parameters
turns the compact fixed-point slices into zero sets with interval horizontal
fibres.  Choosing the band between the appropriate extreme fixed points at the
two endpoints gives opposite endpoint signs, so the monotone-parameter
projection lemma connects a fixed point at one endpoint to the whole interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralStrengthSlices

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaCompactness
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaGammah
open SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open SafeAgents.StockChain.OwnFixedPoint.ZeroSetProjection
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η β x y : ℝ}

/-- Pointwise monotonicity of the own-reference map in nonnegative `γh`,
including the boundary `γh = 0`. -/
theorem stockOwnNext_le_of_gammah_le_nonneg
    {γh₁ γh₂ ζ γr η β x : ℝ}
    (hγh₁ : 0 ≤ γh₁) (hγh : γh₁ ≤ γh₂) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh₁ ζ γr η β x ≤ stockOwnNext γh₂ ζ γr η β x := by
  have hγh₂ : 0 ≤ γh₂ := hγh₁.trans hγh
  have hθ : 0 < η / ζ := div_pos hη hζ
  have ha : (stockStartCount γh₂ ζ) ^ (-(η / ζ)) ≤
      (stockStartCount γh₁ ζ) ^ (-(η / ζ)) :=
    stockStartCount_rpow_neg_div_le_of_gammah_le hγh₁ hγh hζ.le hθ.le
  have hL : stockOwnLoss γh₂ ζ γr η x ≤ stockOwnLoss γh₁ ζ γr η x :=
    stockOwnLoss_le_of_powers_le hγr hx ha le_rfl
  have hT : stockHoldTailLoss γh₂ ζ γr η ≤ stockHoldTailLoss γh₁ ζ γr η :=
    stockHoldTailLoss_le_of_powers_le hγr ha le_rfl
  have hL₁ : 0 < stockOwnLoss γh₁ ζ γr η x :=
    stockOwnLoss_pos_of_mem_Icc hγh₁ hγr hx
  have hL₂ : 0 < stockOwnLoss γh₂ ζ γr η x :=
    stockOwnLoss_pos_of_mem_Icc hγh₂ hγr hx
  have hT₁ : 0 < stockHoldTailLoss γh₁ ζ γr η :=
    stockHoldTailLoss_pos hγh₁ hγr
  have hT₂ : 0 < stockHoldTailLoss γh₂ ζ γr η :=
    stockHoldTailLoss_pos hγh₂ hγr
  have hr : stockOwnRef γh₁ ζ γr η x ≤ stockOwnRef γh₂ ζ γr η x := by
    unfold stockOwnRef
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hL₂ hL₁).2 hL
    linarith
  have hℓ : stockHoldAfter γh₁ ζ γr η ≤ stockHoldAfter γh₂ ζ γr η := by
    unfold stockHoldAfter
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hT₂ hT₁).2 hT
    linarith
  have huse₁ : stockUseAfter γr ≤ stockHoldAfter γh₁ ζ γr η :=
    stockUseAfter_le_stockHoldAfter_of_nonneg hγh₁ hζ hη hγr
  have huse₂ : stockUseAfter γr ≤ stockHoldAfter γh₂ ζ γr η :=
    stockUseAfter_le_stockHoldAfter_of_nonneg hγh₂ hζ hη hγr
  simp only [stockOwnNext_eq_stockLogistic_gap]
  apply stockLogistic_mono
  apply mul_le_mul_of_nonneg_left _ hβ
  exact stockRefGap_le_of_ref_le_of_hold_le huse₁ huse₂ hr hℓ

end SafeAgents.StockChain.OwnFixedPoint.GeneralStrengthSlices

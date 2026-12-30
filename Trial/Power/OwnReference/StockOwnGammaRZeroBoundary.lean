import Trial.Power.OwnReference.StockOwnGammaR
import Trial.Power.OwnReference.StockOwnGammaRBranchContinuity

/-!
# The zero-discount boundary of the `γr` slice

At `γr = 0` the own-reference fixed point is unique and explicit.  The general
one-sided continuity theorems for the extreme branches therefore give their
right-hand limits at zero.  Since every fixed point lies between the least and
greatest fixed points, the same limit holds for an arbitrary fixed-point
selection, without any continuity or measurability assumption on the selection.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammaRZeroBoundary

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GammaRBranchContinuity

variable {γh ζ η β : ℝ}

/-- The least fixed point converges to the explicit zero-discount fixed point
as `γr → 0⁺`. -/
theorem tendsto_stockOwnLeast_gammar_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun γr : ℝ => stockOwnLeast γh ζ γr η β) (𝓝[>] 0)
      (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  have h := continuousWithinAt_stockOwnLeast_gammaR_right
    (γh := γh) (ζ := ζ) (η := η) (β := β) hγh hθ hβ (b := 0) le_rfl
  change Tendsto (fun a : ℝ => stockOwnLeast γh ζ a η β) (𝓝[>] 0)
    (𝓝 (stockOwnLeast γh ζ 0 η β)) at h
  rwa [stockOwnLeast_zero_discount hγh hθ hβ] at h

/-- The greatest fixed point converges to the explicit zero-discount fixed
point as `γr → 0⁺`. -/
theorem tendsto_stockOwnGreatest_gammar_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun γr : ℝ => stockOwnGreatest γh ζ γr η β) (𝓝[>] 0)
      (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  have hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ 0 η β x →
      stockOwnFixedPoint γh ζ 0 η β y → x = y := by
    intro x y hx hy
    exact stockOwnFixedPoint_zero_discount_unique hγh hθ hx hy
  have h := continuousWithinAt_stockOwnGreatest_gammaR_right_of_unique
    (γh := γh) (ζ := ζ) (η := η) (β := β) hγh hθ hβ (b := 0) le_rfl hu
  change Tendsto (fun a : ℝ => stockOwnGreatest γh ζ a η β) (𝓝[>] 0)
    (𝓝 (stockOwnGreatest γh ζ 0 η β)) at h
  rwa [stockOwnGreatest_zero_discount hγh hθ hβ] at h

/-- Both extreme fixed-point branches have the explicit zero-discount limit. -/
theorem tendsto_stockOwnExtremes_gammar_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun γr : ℝ => stockOwnLeast γh ζ γr η β) (𝓝[>] 0)
        (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) ∧
      Tendsto (fun γr : ℝ => stockOwnGreatest γh ζ γr η β) (𝓝[>] 0)
        (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) :=
  ⟨tendsto_stockOwnLeast_gammar_zero_right hγh hθ hβ,
    tendsto_stockOwnGreatest_gammar_zero_right hγh hθ hβ⟩

/-- Every fixed-point selection defined for positive `γr` converges to the
unique zero-discount fixed point as `γr → 0⁺`.  No regularity of the selection
is required. -/
theorem tendsto_gammar_zero_right_of_fixedPoint_selection
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → ℝ}
    (hf : ∀ γr : ℝ, 0 < γr → stockOwnFixedPoint γh ζ γr η β (f γr)) :
    Tendsto f (𝓝[>] 0) (𝓝 (stockLogistic (β * stockHoldAfter γh ζ 0 η))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_stockOwnLeast_gammar_zero_right hγh hθ hβ)
    (tendsto_stockOwnGreatest_gammar_zero_right hγh hθ hβ)
  · filter_upwards [self_mem_nhdsWithin] with γr hγr
    exact stockOwnLeast_le_of_fixedPoint hγh hθ hγr.le hβ (hf γr hγr)
  · filter_upwards [self_mem_nhdsWithin] with γr hγr
    exact le_stockOwnGreatest_of_fixedPoint hγh hθ hγr.le hβ (hf γr hγr)

end SafeAgents.StockChain.OwnFixedPoint.GammaRZeroBoundary

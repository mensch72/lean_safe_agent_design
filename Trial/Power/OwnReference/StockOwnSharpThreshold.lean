import Trial.Power.OwnReference.StockOwnSmallStrengthHomotopy

/-!
# Sharp uniform small-strength threshold in the `γr` slice

The loss-ratio estimate in `StockOwnGammaRSmallStrength` gives the constant
`max ((1-S)/S) ((1-c)/c)`.  This file uses that estimate directly, rather than
the weaker planned constant `(2-S-c)/min S c`, in the uniform uniqueness and
connected-component theorems.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open Set Filter
open scoped Topology

variable {γh ζ η β : ℝ}

/-- Uniform existence and uniqueness for every `γr ≥ 0` under the sharp
loss-ratio threshold. -/
theorem stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_sharp
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
      ((1 - stockLossC ζ η) / stockLossC ζ η) ≤ 4 * Real.log 2)
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ (γr : ℝ) η β x := by
  have hr : 0 ≤ (γr : ℝ) := γr.property
  have hH : 0 < stockHoldLoss γh ζ (γr : ℝ) η :=
    stockHoldLoss_pos hγh.le hr
  have hΔ := stockUseLoss_sub_stockHoldLoss_le_sharp hγh hθ hr
  have hmain : β * (stockUseLoss γh ζ (γr : ℝ) η -
      stockHoldLoss γh ζ (γr : ℝ) η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ (γr : ℝ) η := by
    calc
      β * (stockUseLoss γh ζ (γr : ℝ) η - stockHoldLoss γh ζ (γr : ℝ) η)
          ≤ β * (max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
            ((1 - stockLossC ζ η) / stockLossC ζ η) *
              stockHoldLoss γh ζ (γr : ℝ) η) :=
        mul_le_mul_of_nonneg_left hΔ hβ
      _ = (β * max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
            ((1 - stockLossC ζ η) / stockLossC ζ η)) *
              stockHoldLoss γh ζ (γr : ℝ) η := by ring
      _ ≤ (4 * Real.log 2) * stockHoldLoss γh ζ (γr : ℝ) η :=
        mul_le_mul_of_nonneg_right hsmall hH.le
  exact existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hr hβ hmain

/-- Under the sharp uniform small-strength bound the subtype-valued map has a
unique fixed point in every `γr` fibre. -/
theorem gammaRMap_existsUnique_of_small_beta_sharp
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
      ((1 - stockLossC ζ η) / stockLossC ζ η) ≤ 4 * Real.log 2) :
    ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y := by
  intro γr
  obtain ⟨x, hx, hxu⟩ :=
    stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_sharp hγh hζ hθ hβ hsmall γr
  have hxhalf : 1 / 2 ≤ x :=
    stockOwnFixedPoint_ge_half hγh hθ γr.property hβ hx
  have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
  let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ (γr : ℝ) η β x = x
    exact hx.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ (γr : ℝ) η β y'.1 := by
      have hval := congrArg Subtype.val hy'
      change stockOwnNext γh ζ (γr : ℝ) η β y'.1 = y'.1 at hval
      change y'.1 = stockOwnNext γh ζ (γr : ℝ) η β y'.1
      exact hval.symm
    simpa [y] using hxu y'.1 hy''

/-- **Sharp small-strength `γr` homotopy.**  When
`β * max ((1-S)/S) ((1-c)/c) ≤ 4 log 2`, the connected component through the
unique zero-discount fixed point projects onto all of `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_small_beta_sharp
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
      ((1 - stockLossC ζ η) / stockLossC ζ η) ≤ 4 * Real.log 2) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  have hunique := gammaRMap_existsUnique_of_small_beta_sharp hγh hζ hθ hβ hsmall
  have hx₀ : stockOwnFixedPoint γh ζ 0 η β
      (stockLogistic (β * stockHoldAfter γh ζ 0 η)) :=
    stockOwnFixedPoint_zero_discount hγh hθ β
  have hx₀half : 1 / 2 ≤ stockLogistic (β * stockHoldAfter γh ζ 0 η) :=
    stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀
  have hx₀1 : stockLogistic (β * stockHoldAfter γh ζ 0 η) ≤ 1 :=
    (stockOwnFixedPoint_bounds hx₀).2.le
  exact fst_connectedComponentIn_stockOwnSγr_of_unique γh ζ η β hγh hζ hθ hβ
    hunique hx₀ hx₀half hx₀1

end SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

import Trial.Power.OwnReference.StockOwnParameterInfrastructure
import Trial.Power.OwnReference.StockOwnGammaRSmallStrength

/-!
# The small-strength `γr` homotopy of the stock own-reference fixed point

The uniform loss-gap bound of `StockOwnGammaRSmallStrength` makes the
small-strength uniqueness criterion hold for every `γr ≥ 0` at once.  The
abstract selection theorem, packaged for the `γr` slice in
`StockOwnParameterInfrastructure`, then gives a connected slice.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open Set Filter
open scoped Topology

variable {γh ζ η β : ℝ}

/-- Under the uniform small-strength bound the own-reference equation has a
unique solution at every `γr ≥ 0`. -/
theorem stockOwnFixedPoint_existsUnique_of_gammaR_small_beta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * (2 - stockLossS γh ζ η - stockLossC ζ η) ≤
      4 * Real.log 2 * min (stockLossS γh ζ η) (stockLossC ζ η))
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ (γr : ℝ) η β x := by
  set S := stockLossS γh ζ η
  set c := stockLossC ζ η
  set r : ℝ := (γr : ℝ)
  have hr : 0 ≤ r := γr.property
  have hS0 : 0 < S := stockLossS_pos hγh.le (ζ := ζ) (η := η)
  have hc0 : 0 < c := stockLossC_pos ζ η
  have hS1 : 0 ≤ 1 - S := by
    have := stockLossS_lt_one (η := η) hγh hθ
    dsimp [S]
    linarith
  have hc1 : 0 ≤ 1 - c := by
    have := stockLossC_lt_one (ζ := ζ) (η := η) hθ
    dsimp [c]
    linarith
  have hm0 : 0 < min S c := lt_min hS0 hc0
  have hmS : min S c ≤ S := min_le_left S c
  have hmc : min S c ≤ c := min_le_right S c
  have hH : stockHoldLoss γh ζ r η = S * (1 + r) + c * r ^ 2 := by
    dsimp [S, c, r]
    exact stockHoldLoss_eq_formula γh ζ r η
  have hDelta : stockUseLoss γh ζ r η - stockHoldLoss γh ζ r η =
      r * (1 - S) + r ^ 2 * (1 - c) := by
    dsimp [S, c, r]
    exact stockUseLoss_sub_stockHoldLoss_eq γh ζ r η
  have hHlower : min S c * (1 + r + r ^ 2) ≤ stockHoldLoss γh ζ r η := by
    rw [hH]
    have h1 : min S c * (1 + r) ≤ S * (1 + r) :=
      mul_le_mul_of_nonneg_right hmS (by linarith)
    have h2 : min S c * r ^ 2 ≤ c * r ^ 2 :=
      mul_le_mul_of_nonneg_right hmc (sq_nonneg r)
    nlinarith
  have hquad : r * (1 - S) + r ^ 2 * (1 - c) ≤
      (2 - S - c) * (1 + r + r ^ 2) := by
    have h2eq : 2 - S - c = (1 - S) + (1 - c) := by ring
    rw [h2eq]
    have hgr1 : r ≤ 1 + r + r ^ 2 := by linarith [sq_nonneg r]
    have hgr2 : r ^ 2 ≤ 1 + r + r ^ 2 := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hgr1 hS1
    have hm2 := mul_le_mul_of_nonneg_left hgr2 hc1
    nlinarith
  have hΔle : stockUseLoss γh ζ r η - stockHoldLoss γh ζ r η ≤
      (2 - S - c) * (1 + r + r ^ 2) := by
    rw [hDelta]
    exact hquad
  have hHpos : 0 < stockHoldLoss γh ζ r η :=
    stockHoldLoss_pos (γh := γh) (ζ := ζ) (γr := r) (η := η) hγh.le hr
  have hmain : β * (stockUseLoss γh ζ r η - stockHoldLoss γh ζ r η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ r η := by
    have hstep1 : β * (stockUseLoss γh ζ r η - stockHoldLoss γh ζ r η) ≤
        β * ((2 - S - c) * (1 + r + r ^ 2)) :=
      mul_le_mul_of_nonneg_left hΔle hβ
    have hstep2 : β * ((2 - S - c) * (1 + r + r ^ 2)) ≤
        4 * Real.log 2 * (min S c * (1 + r + r ^ 2)) := by
      have h := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 1 + r + r ^ 2)
      calc
        β * ((2 - S - c) * (1 + r + r ^ 2))
            = (β * (2 - S - c)) * (1 + r + r ^ 2) := by ring
        _ ≤ (4 * Real.log 2 * min S c) * (1 + r + r ^ 2) := h
        _ = 4 * Real.log 2 * (min S c * (1 + r + r ^ 2)) := by ring
    have hstep3 : 4 * Real.log 2 * (min S c * (1 + r + r ^ 2)) ≤
        4 * Real.log 2 * stockHoldLoss γh ζ r η :=
      mul_le_mul_of_nonneg_left hHlower (by positivity)
    exact hstep1.trans (hstep2.trans hstep3)
  exact existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hr hβ hmain

/-- Under the uniform small-strength bound the subtype-valued map has a unique
fixed point in every `γr` fibre. -/
theorem gammaRMap_existsUnique_of_small_beta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * (2 - stockLossS γh ζ η - stockLossC ζ η) ≤
      4 * Real.log 2 * min (stockLossS γh ζ η) (stockLossC ζ η)) :
    ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y := by
  intro γr
  obtain ⟨x, hx, hxu⟩ :=
    stockOwnFixedPoint_existsUnique_of_gammaR_small_beta hγh hζ hθ hβ hsmall γr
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

/-- **The small-strength `γr` homotopy.**  When
`β (2 − S − c) ≤ 4 log 2 · min S c` with `S = (1 + γh^ζ)^(−η/ζ)` and
`c = 2^(−η/ζ)`, the connected component of the `γr` slice through the unique
zero-discount fixed point projects onto all of `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_small_beta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β * (2 - stockLossS γh ζ η - stockLossC ζ η) ≤
      4 * Real.log 2 * min (stockLossS γh ζ η) (stockLossC ζ η)) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  have hunique := gammaRMap_existsUnique_of_small_beta hγh hζ hθ hβ hsmall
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

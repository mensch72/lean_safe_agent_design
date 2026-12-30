import Trial.Power.OwnReference.StockOwnTotalMultiplicity
import Trial.Power.OwnReference.StockOwnRoot

/-!
# Boundary regimes and total multiplicity of own-reference fixed points

The two non-strict outer regimes have the same fixed-point equation as their
strict interiors.  Thus a fixed point below the use power is `1 / 2`, and a
fixed point above the hold power is the soft benchmark.  The remaining part of
this file combines these endpoint characterisations with the middle-regime
quadratic derivative bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TotalBoundary

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.RootAnalysis
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- A fixed point whose reference is at most the use continuation power is
exactly `1 / 2`; this includes the boundary `ref = use`. -/
theorem eq_half_of_stockOwnFixedPoint_of_ref_le_use
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hr : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr) : x = 1 / 2 := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  have hΔ : stockOwnDelta γh ζ γr η x = 0 :=
    stockOwnDelta_eq_zero_of_le hℓ hr
  have hnext : stockOwnNext γh ζ γr η β x = 1 / 2 := by
    rw [stockOwnNext_eq_exp, hΔ, mul_zero, Real.exp_zero]
    norm_num
  have h := hx
  unfold stockOwnFixedPoint at h
  exact h.trans hnext

/-- A fixed point whose reference is at least the hold continuation power is
exactly the soft benchmark; this includes the boundary `ref = hold`. -/
theorem eq_stockSoftBenchmark_of_stockOwnFixedPoint_of_hold_le_ref
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hr : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η x) :
    x = stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  have hnext : stockOwnNext γh ζ γr η β x =
      stockSoftBenchmark β (stockHoldAfter γh ζ γr η) (stockUseAfter γr) := by
    rw [stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_full_of_le hℓ hr]
    rfl
  have h := hx
  unfold stockOwnFixedPoint at h
  exact h.trans hnext

/-- A fixed point with an earlier fixed point cannot lie in the non-strict low
reference regime. -/
theorem use_lt_ref_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 ≤ β)
    {s t : ℝ} (hst : s < t)
    (hs : stockOwnFixedPoint γh ζ γr η β s)
    (ht : stockOwnFixedPoint γh ζ γr η β t) :
    stockUseAfter γr < stockOwnRef γh ζ γr η t := by
  by_contra! hr
  have htHalf := eq_half_of_stockOwnFixedPoint_of_ref_le_use hγh hθ hγr ht hr
  have hsHalf := stockOwnFixedPoint_ge_half hγh hθ hγr hβ hs
  linarith

/-- A fixed point with a later fixed point cannot lie in the non-strict high
reference regime. -/
theorem ref_lt_hold_of_stockOwnFixedPoint_of_lt_of_stockOwnFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 ≤ β)
    {t u : ℝ} (htu : t < u)
    (ht : stockOwnFixedPoint γh ζ γr η β t)
    (hu : stockOwnFixedPoint γh ζ γr η β u) :
    stockOwnRef γh ζ γr η t < stockHoldAfter γh ζ γr η := by
  by_contra! hr
  have htSoft := eq_stockSoftBenchmark_of_stockOwnFixedPoint_of_hold_le_ref
    hγh hθ hγr ht hr
  have huSoft := stockOwnFixedPoint_le
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le hβ hu
  have huSoft' : u ≤ stockSoftBenchmark β (stockHoldAfter γh ζ γr η)
      (stockUseAfter γr) := by
    simpa only [stockSoftBenchmark, stockLogistic] using huSoft
  linarith

/-- The explicit middle-regime derivative is positive when its associated
upward quadratic is positive. -/
theorem stockOwnMiddlePhiDeriv_pos_of_quadratic_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hQ : 0 < β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x ^ 2 -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x +
        Real.log 2 * stockUseLoss γh ζ γr η) :
    0 < stockOwnMiddlePhiDeriv γh ζ γr η β x := by
  have hL : 0 < stockOwnLoss γh ζ γr η x :=
    stockOwnLoss_pos_on hγh.le hγr.le hx0.le hx1.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := Real.log 2 * stockOwnLoss γh ζ γr η x * x * (1 - x)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hid : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x ^ 2 -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x +
        Real.log 2 * stockUseLoss γh ζ γr η =
      D * stockOwnMiddlePhiDeriv γh ζ γr η β x := by
    dsimp [D, stockOwnMiddlePhiDeriv, stockLogOddsDeriv]
    field_simp [hL.ne', hlog.ne', hx0.ne', (sub_pos.mpr hx1).ne']
    unfold stockOwnLoss
    ring
  have hmul : D * 0 < D * stockOwnMiddlePhiDeriv γh ζ γr η β x := by
    rw [mul_zero, ← hid]
    exact hQ
  exact lt_of_mul_lt_mul_left hmul hD.le

/-- A zero of the explicit middle-regime derivative satisfies the upward
quadratic equation, packaged using `stockOwnMiddlePhiDeriv`. -/
theorem stockOwnMiddleQuad_eq_zero_of_stockOwnMiddlePhiDeriv_eq_zero
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {β x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hd : stockOwnMiddlePhiDeriv γh ζ γr η β x = 0) :
    β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x ^ 2 -
      (β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * x +
        Real.log 2 * stockUseLoss γh ζ γr η = 0 := by
  have h := stockOwnMiddleDeriv_eq_zero_quadratic hγh hγr hx0 hx1
    (by simpa only [stockOwnMiddlePhiDeriv, stockLogOddsDeriv] using hd)
  linear_combination h

end SafeAgents.StockChain.OwnFixedPoint.TotalBoundary

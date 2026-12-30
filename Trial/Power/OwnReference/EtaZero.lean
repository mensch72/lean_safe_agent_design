import Trial.Power.OwnReference.StockOwnSoftComparison
import Trial.Power.OwnReference.StockOwnEtaSlice

/-!
# Fixed-point formula at zero human-stock exponent

At `η = 0` the constants `S = (1 + γh^ζ)^(-η/ζ)` and `c = 2^(-η/ζ)` are both `1`, so the two
continuation powers coincide and the own-reference map is constant `1/2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EtaZero

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

/-- At zero human-stock exponent the two continuation powers coincide. -/
theorem stockHoldAfter_zero_eta (γh ζ γr : ℝ) (hγh : 0 ≤ γh) (_hζ : 0 < ζ) :
    stockHoldAfter γh ζ γr 0 = stockUseAfter γr := by
  unfold stockHoldAfter stockUseAfter
  congr 1
  unfold stockHoldTailLoss stockUseTailLoss
  have hsc : stockStartCount γh ζ ≠ 0 := by
    unfold stockStartCount
    have h : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh ζ
    linarith
  norm_num [hsc]

/-- At zero human-stock exponent the own-reference map is constant `1/2`. -/
theorem stockOwnNext_zero_eta (γh ζ γr β x : ℝ) (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnNext γh ζ γr 0 β x = 1 / 2 := by
  rw [stockOwnNext_eq_stockLogistic_gap, stockHoldAfter_zero_eta γh ζ γr hγh hζ]
  have hgap : stockRefGap (stockOwnRef γh ζ γr 0 x) (stockUseAfter γr) (stockUseAfter γr) = 0 := by
    unfold stockRefGap
    ring
  rw [hgap, mul_zero, stockLogistic_zero]

/-- At zero human-stock exponent the fixed point is unique, namely `1/2`. -/
theorem stockOwnFixedPoint_zero_eta_iff (γh ζ γr β x : ℝ) (hγh : 0 ≤ γh) (hζ : 0 < ζ) :
    stockOwnFixedPoint γh ζ γr 0 β x ↔ x = 1 / 2 := by
  rw [stockOwnFixedPoint, stockOwnNext_zero_eta γh ζ γr β x hγh hζ]

end SafeAgents.StockChain.OwnFixedPoint.EtaZero

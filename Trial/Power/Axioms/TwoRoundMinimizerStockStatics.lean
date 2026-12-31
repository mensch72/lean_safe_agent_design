import Trial.Power.Axioms.TwoRatesFixedStateGeneralGlobal
import Trial.Power.Axioms.TwoRatesGeneralMinimizerGlobal

/-!
# Stock comparative statics of the exact two-round minimiser

The regime threshold depends only on `a`, `g` and `θ`, not on the stock `R`.
Consequently the exact minimiser is homogeneous of degree one in `R`, while
the minimum value is homogeneous of degree `-θ`.  This file packages the two
merged regimes into a single minimiser and proves these comparative statics.
-/

namespace SafeAgents.TwoRates

open Set

namespace StockStatics

/-- The exact global minimiser of the two-round fixed-state value on `(0, R)`.
The first branch is the interior stock-branch critical point; the second is
the regime crossing. -/
noncomputable def twoRoundMinimizer (a g θ R : ℝ) : ℝ :=
  if a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1 then
    twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R
  else
    a * R

/-- The minimum two-round fixed-state value at stock bound `R`. -/
noncomputable def twoRoundMinimumValue (a R g θ : ℝ) : ℝ :=
  roundFixedStateValue 2 a R (twoRoundMinimizer a g θ R) g θ

/-- The critical point is homogeneous of degree one in the stock bound. -/
theorem twoRoundStockCriticalPoint_scale (θ C R c : ℝ) :
    twoRoundStockCriticalPoint θ C (c * R) =
      c * twoRoundStockCriticalPoint θ C R := by
  unfold twoRoundStockCriticalPoint
  ring

/-- The packaged minimiser is homogeneous of degree one in the stock bound. -/
theorem twoRoundMinimizer_scale (a g θ R c : ℝ) :
    twoRoundMinimizer a g θ (c * R) = c * twoRoundMinimizer a g θ R := by
  unfold twoRoundMinimizer
  split_ifs with hcond
  · exact twoRoundStockCriticalPoint_scale θ (g * (1 - a) ^ θ) R c
  · ring

/-- The packaged minimiser lies in the feasible open interval. -/
theorem twoRoundMinimizer_mem {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    twoRoundMinimizer a g θ R ∈ Ioo 0 R := by
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  unfold twoRoundMinimizer
  split_ifs with hcond
  · exact ⟨twoRoundStockCriticalPoint_pos hθ hC hR,
      twoRoundStockCriticalPoint_lt hθ hC hR⟩
  · constructor
    · exact mul_pos ha hR
    · simpa using mul_lt_mul_of_pos_right ha1 hR

/-- The packaged minimiser is the global minimiser in either regime. -/
theorem twoRoundMinimizer_isMinOn {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    IsMinOn (fun x => roundFixedStateValue 2 a R x g θ) (Ioo 0 R)
      (twoRoundMinimizer a g θ R) := by
  unfold twoRoundMinimizer
  split_ifs with hcond
  · exact roundFixedStateValue_two_isMinOn_critical_rpow ha ha1 hg hθ hR hcond
  · exact roundFixedStateValue_two_isMinOn_cross_rpow ha ha1 hg hθ hR
      (le_of_not_ge hcond)

/-- At the minimum value, the feasible point is exactly the packaged minimiser. -/
theorem roundFixedStateValue_two_eq_twoRoundMinimumValue_iff {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : x ∈ Ioo 0 R) :
    roundFixedStateValue 2 a R x g θ = twoRoundMinimumValue a R g θ ↔
      x = twoRoundMinimizer a g θ R := by
  by_cases hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimumValue, twoRoundMinimizer, if_pos hcond]
    rw [roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR hcond]
    exact roundFixedStateValue_two_eq_critical_iff ha ha1 hg hθ hR hcond hx
  · have hcond' : 1 ≤ a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) :=
      le_of_not_ge hcond
    simp only [twoRoundMinimumValue, twoRoundMinimizer, if_neg hcond]
    rw [roundFixedStateValue_two_cross_value ha ha1 hg hθ hR]
    exact roundFixedStateValue_two_eq_cross_iff ha ha1 hg hθ hR hcond' hx

/-- The critical point strictly increases with the stock bound. -/
theorem twoRoundStockCriticalPoint_lt_of_stock_lt {θ C R S : ℝ}
    (_hθ : 0 < θ) (hC : 0 < C) (_hR : 0 < R) (hRS : R < S) :
    twoRoundStockCriticalPoint θ C R < twoRoundStockCriticalPoint θ C S := by
  have hd : 0 < twoRoundStockRoot θ C := twoRoundStockRoot_pos hC
  have hden : 0 < 1 + twoRoundStockRoot θ C := by linarith
  unfold twoRoundStockCriticalPoint
  exact (div_lt_div_iff_of_pos_right hden).2 hRS

/-- The exact minimiser strictly increases with the stock bound. -/
theorem twoRoundMinimizer_lt_of_stock_lt {a R S g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hRS : R < S) :
    twoRoundMinimizer a g θ R < twoRoundMinimizer a g θ S := by
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  by_cases hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimizer, if_pos hcond]
    exact twoRoundStockCriticalPoint_lt_of_stock_lt hθ hC hR hRS
  · simp only [twoRoundMinimizer, if_neg hcond]
    exact mul_lt_mul_of_pos_left hRS ha

/-- The abstract critical value strictly decreases with the stock bound. -/
theorem twoRoundCriticalValue_lt_of_stock_lt {θ C R S : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S) :
    (1 + twoRoundStockRoot θ C) ^ (θ + 1) / S ^ θ <
      (1 + twoRoundStockRoot θ C) ^ (θ + 1) / R ^ θ := by
  have hS : 0 < S := hR.trans hRS
  have hd : 0 < twoRoundStockRoot θ C := twoRoundStockRoot_pos hC
  have hcoef : 0 < (1 + twoRoundStockRoot θ C) ^ (θ + 1) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow : S ^ (-θ) < R ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hS hR (neg_lt_zero.mpr hθ)).2 hRS
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hS.le,
    ← Real.rpow_neg hR.le]
  exact mul_lt_mul_of_pos_left hpow hcoef

/-- The crossing value strictly decreases with the stock bound. -/
theorem twoRoundCrossValue_lt_of_stock_lt {a R S g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) :
    (a ^ (-θ) + g) * S ^ (-θ) < (a ^ (-θ) + g) * R ^ (-θ) := by
  have hS : 0 < S := hR.trans hRS
  have hcoef : 0 < a ^ (-θ) + g :=
    add_pos (Real.rpow_pos_of_pos ha _) hg
  have hpow : S ^ (-θ) < R ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hS hR (neg_lt_zero.mpr hθ)).2 hRS
  exact mul_lt_mul_of_pos_left hpow hcoef

/-- The exact minimum value strictly decreases with the stock bound. -/
theorem twoRoundMinimumValue_lt_of_stock_lt {a R S g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hRS : R < S) :
    twoRoundMinimumValue a S g θ < twoRoundMinimumValue a R g θ := by
  have hS : 0 < S := hR.trans hRS
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ)
  by_cases hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimumValue, twoRoundMinimizer, if_pos hcond]
    rw [roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hS hcond,
      roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR hcond]
    exact twoRoundCriticalValue_lt_of_stock_lt hθ hC hR hRS
  · simp only [twoRoundMinimumValue, twoRoundMinimizer, if_neg hcond]
    rw [roundFixedStateValue_two_cross_value ha ha1 hg hθ hS,
      roundFixedStateValue_two_cross_value ha ha1 hg hθ hR]
    exact twoRoundCrossValue_lt_of_stock_lt ha hg hθ hR hRS

/-- Scaling the stock bound scales the exact minimum value by `c ^ (-θ)`. -/
theorem twoRoundMinimumValue_scale {a R g θ c : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hc : 0 < c) :
    twoRoundMinimumValue a (c * R) g θ =
      c ^ (-θ) * twoRoundMinimumValue a R g θ := by
  have hCR : 0 < c * R := mul_pos hc hR
  rw [twoRoundMinimumValue, twoRoundMinimizer_scale]
  by_cases hcond : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ≤ 1
  · simp only [twoRoundMinimumValue, twoRoundMinimizer, if_pos hcond]
    rw [← twoRoundStockCriticalPoint_scale θ (g * (1 - a) ^ θ) R c]
    rw [roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hCR hcond,
      roundFixedStateValue_two_critical_eq_rpow ha ha1 hg hθ hR hcond]
    rw [Real.mul_rpow hc.le hR.le, Real.rpow_neg hc.le]
    field_simp [(Real.rpow_pos_of_pos hc θ).ne',
      (Real.rpow_pos_of_pos hR θ).ne']
  · simp only [twoRoundMinimumValue, twoRoundMinimizer, if_neg hcond]
    rw [show c * (a * R) = a * (c * R) by ring]
    rw [roundFixedStateValue_two_cross_value ha ha1 hg hθ hCR,
      roundFixedStateValue_two_cross_value ha ha1 hg hθ hR,
      Real.mul_rpow hc.le hR.le]
    ring

end StockStatics

end SafeAgents.TwoRates

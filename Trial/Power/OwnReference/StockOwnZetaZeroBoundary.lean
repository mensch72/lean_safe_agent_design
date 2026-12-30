import Trial.Power.OwnReference.StockOwnScaling

/-!
# The degenerate right boundary `ζ = 0` of the stock own-reference losses

For fixed `γh > 0` and `η > 0`, both negative powers tend to zero as
`ζ → 0⁺`.  The hold and use losses consequently have different explicit
limits.  The literal definitions at `ζ = 0` do not extend either loss
continuously: division by zero makes both exponents zero there.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount

variable {γh ζ γr η x : ℝ}

/-- The start count tends to `2` as `ζ → 0⁺`. -/
theorem tendsto_stockStartCount_zero_right (hγh : 0 < γh) :
    Tendsto (fun ζ : ℝ => stockStartCount γh ζ) (𝓝[>] 0) (𝓝 2) := by
  have hcont : Continuous (fun ζ : ℝ => γh ^ ζ) :=
    Real.continuous_const_rpow hγh.ne'
  have hpow : Tendsto (fun ζ : ℝ => γh ^ ζ) (𝓝[>] 0) (𝓝 1) := by
    have h := hcont.tendsto 0
    rw [Real.rpow_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add hpow
  norm_num at h
  simpa [stockStartCount] using h

/-- The exponent ratio `η / ζ` tends to `+∞` as `ζ → 0⁺`. -/
theorem tendsto_eta_div_zero_right (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => η / ζ) (𝓝[>] 0) atTop := by
  have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_mul_const hη
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- The negative exponent ratio tends to `-∞` as `ζ → 0⁺`. -/
theorem tendsto_neg_eta_div_zero_right (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => -(η / ζ)) (𝓝[>] 0) atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_eta_div_zero_right hη)

/-- The second negative power tends to zero as `ζ → 0⁺`. -/
theorem tendsto_two_rpow_neg_eta_div_zero_right (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => (2 : ℝ) ^ (-(η / ζ))) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun ζ : ℝ => Real.log 2 * (-(η / ζ)))
      (𝓝[>] 0) atBot :=
    Filter.Tendsto.pos_mul_atBot (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      tendsto_const_nhds (tendsto_neg_eta_div_zero_right hη)
  have hexp := Real.tendsto_exp_atBot.comp hmul
  simpa only [Function.comp_def,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] using hexp

/-- The varying-base negative power tends to zero as `ζ → 0⁺`. -/
theorem tendsto_stockStartCount_rpow_neg_eta_div_zero_right
    (hγh : 0 < γh) (hη : 0 < η) :
    Tendsto (fun ζ : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hbase := tendsto_stockStartCount_zero_right hγh
  have hlog : Tendsto (fun ζ : ℝ => Real.log (stockStartCount γh ζ))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := hbase.log (by norm_num)
  have hmul : Tendsto
      (fun ζ : ℝ => Real.log (stockStartCount γh ζ) * (-(η / ζ)))
      (𝓝[>] 0) atBot :=
    Filter.Tendsto.pos_mul_atBot (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      hlog (tendsto_neg_eta_div_zero_right hη)
  have hexp := Real.tendsto_exp_atBot.comp hmul
  simpa only [Function.comp_def,
    Real.rpow_def_of_pos (stockStartCount_pos hγh.le)] using hexp

/-- The hold-tail loss tends to zero as `ζ → 0⁺`. -/
theorem tendsto_stockHoldTailLoss_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (_hγr : 0 ≤ γr) :
    Tendsto (fun ζ : ℝ => stockHoldTailLoss γh ζ γr η) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_zero_right hγh hη
  have h₂ := tendsto_two_rpow_neg_eta_div_zero_right hη
  simpa [stockHoldTailLoss] using h₁.add (Filter.Tendsto.const_mul γr h₂)

/-- The full hold loss tends to zero as `ζ → 0⁺`. -/
theorem tendsto_stockHoldLoss_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) :
    Tendsto (fun ζ : ℝ => stockHoldLoss γh ζ γr η) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_zero_right hγh hη
  have htail := tendsto_stockHoldTailLoss_zero_right hγh hη hγr
  simpa [stockHoldLoss] using h₁.add (Filter.Tendsto.const_mul γr htail)

/-- The full use loss tends to `γr + γr²` as `ζ → 0⁺`. -/
theorem tendsto_stockUseLoss_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (_hγr : 0 ≤ γr) :
    Tendsto (fun ζ : ℝ => stockUseLoss γh ζ γr η)
      (𝓝[>] 0) (𝓝 (γr + γr ^ 2)) := by
  have h₁ := tendsto_stockStartCount_rpow_neg_eta_div_zero_right hγh hη
  have h := h₁.add (tendsto_const_nhds (x := γr * (1 + γr)))
  convert h using 1 <;> simp [stockUseLoss, stockUseTailLoss] <;> ring

/-- The mixed own loss has the explicit right limit
`(1 - x) * (γr + γr²)`. -/
theorem tendsto_stockOwnLoss_zero_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (x : ℝ) :
    Tendsto (fun ζ : ℝ => stockOwnLoss γh ζ γr η x)
      (𝓝[>] 0) (𝓝 ((1 - x) * (γr + γr ^ 2))) := by
  have hH := tendsto_stockHoldLoss_zero_right hγh hη hγr
  have hU := tendsto_stockUseLoss_zero_right hγh hη hγr
  have h := (Filter.Tendsto.const_mul x hH).add
    (Filter.Tendsto.const_mul (1 - x) hU)
  convert h using 1 <;> simp [stockOwnLoss] <;> ring

/-- At the literal parameter `ζ = 0`, the start count is `2`. -/
@[simp] theorem stockStartCount_zero_zeta (γh : ℝ) :
    stockStartCount γh 0 = 2 := by
  norm_num [stockStartCount]

/-- At the literal parameter `ζ = 0`, the hold-tail loss is `1 + γr`. -/
@[simp] theorem stockHoldTailLoss_zero_zeta (γh γr η : ℝ) :
    stockHoldTailLoss γh 0 γr η = 1 + γr := by
  simp [stockHoldTailLoss]

/-- At the literal parameter `ζ = 0`, the full hold loss is
`1 + γr + γr²`, not its right limit. -/
@[simp] theorem stockHoldLoss_zero_zeta (γh γr η : ℝ) :
    stockHoldLoss γh 0 γr η = 1 + γr + γr ^ 2 := by
  simp [stockHoldLoss]
  ring

/-- At the literal parameter `ζ = 0`, the full use loss is
`1 + γr + γr²`, not its right limit. -/
@[simp] theorem stockUseLoss_zero_zeta (γh γr η : ℝ) :
    stockUseLoss γh 0 γr η = 1 + γr + γr ^ 2 := by
  simp [stockUseLoss, stockUseTailLoss]
  ring

/-- The literal hold-loss function is not continuous at `ζ = 0`. -/
theorem not_continuousAt_stockHoldLoss_zero
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) :
    ¬ ContinuousAt (fun ζ : ℝ => stockHoldLoss γh ζ γr η) 0 := by
  intro hcont
  have hright : Tendsto (fun ζ : ℝ => stockHoldLoss γh ζ γr η)
      (𝓝[>] 0) (𝓝 (stockHoldLoss γh 0 γr η)) :=
    hcont.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique
    (tendsto_stockHoldLoss_zero_right hγh hη hγr) hright
  rw [stockHoldLoss_zero_zeta] at heq
  nlinarith [sq_nonneg γr]

/-- The literal use-loss function is not continuous at `ζ = 0`. -/
theorem not_continuousAt_stockUseLoss_zero
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) :
    ¬ ContinuousAt (fun ζ : ℝ => stockUseLoss γh ζ γr η) 0 := by
  intro hcont
  have hright : Tendsto (fun ζ : ℝ => stockUseLoss γh ζ γr η)
      (𝓝[>] 0) (𝓝 (stockUseLoss γh 0 γr η)) :=
    hcont.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique
    (tendsto_stockUseLoss_zero_right hγh hη hγr) hright
  rw [stockUseLoss_zero_zeta] at heq
  linarith

end SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

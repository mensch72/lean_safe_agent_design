import Trial.Power.Axioms.TwoRatesStockChain

/-!
# Closed forms for the stock chain's pure-trajectory losses

These lemmas isolate the policy-independent arithmetic in the own-reference
calculation.  `stockOwnHoldLoss` and `stockOwnUseLoss` are the two-date losses
after `hold` and `use`; `stockOwnStartHoldLoss` and `stockOwnStartUseLoss` also
include the date-zero summand.
-/

namespace SafeAgents.StockChain

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval

variable {γh ζ γr η : ℝ}

/-- The discounted loss along `s1hold → doneHold`. -/
noncomputable def stockOwnHoldLoss (γh ζ γr η : ℝ) : ℝ :=
  (1 + γh ^ ζ) ^ (-(η / ζ)) + γr * (2 : ℝ) ^ (-(η / ζ))

/-- The discounted loss along `s1use → doneUse`. -/
noncomputable def stockOwnUseLoss (_γh _ζ γr _η : ℝ) : ℝ :=
  1 + γr

/-- The discounted loss along `s0 → s1hold → doneHold`. -/
noncomputable def stockOwnStartHoldLoss (γh ζ γr η : ℝ) : ℝ :=
  (1 + γr) * (1 + γh ^ ζ) ^ (-(η / ζ)) +
    γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))

/-- The discounted loss along `s0 → s1use → doneUse`. -/
noncomputable def stockOwnStartUseLoss (γh ζ γr η : ℝ) : ℝ :=
  (1 + γh ^ ζ) ^ (-(η / ζ)) + γr + γr ^ 2

/-- The two-date hold loss, computed from the five stock counts. -/
theorem stockOwn_discSum_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1hold = FinDist.pure .rest) :
    discSum γr ((.s1hold :: [.doneHold]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        stockOwnHoldLoss γh ζ γr η := by
  simp only [List.map_cons, List.map_nil, discSum_cons,
    discSum_nil, mul_zero, add_zero]
  rw [stock_count_s1hold hπ hrest, stock_count_doneHold hπ]
  rfl

/-- The two-date use loss, computed from the five stock counts. -/
theorem stockOwn_discSum_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ) :
    discSum γr ((.s1use :: [.doneUse]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        stockOwnUseLoss γh ζ γr η := by
  simp only [List.map_cons, List.map_nil, discSum_cons,
    discSum_nil, mul_zero, add_zero]
  rw [stock_count_s1use hπ hrest hζ, stock_count_doneUse hπ hζ, Real.one_rpow]
  simp [stockOwnUseLoss]

/-- The three-date hold loss, including the policy-independent count at `s0`. -/
theorem stockOwn_discSum_s0_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1hold = FinDist.pure .rest) :
    discSum γr ((.s0 :: .s1hold :: [.doneHold]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        stockOwnStartHoldLoss γh ζ γr η := by
  simp only [List.map_cons, List.map_nil, discSum_cons,
    discSum_nil, mul_zero, add_zero]
  rw [stock_count_s0 hπ, stock_count_s1hold hπ hrest, stock_count_doneHold hπ]
  simp only [stockOwnStartHoldLoss]
  ring

/-- The three-date use loss, including the policy-independent count at `s0`. -/
theorem stockOwn_discSum_s0_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ) :
    discSum γr ((.s0 :: .s1use :: [.doneUse]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        stockOwnStartUseLoss γh ζ γr η := by
  simp only [List.map_cons, List.map_nil, discSum_cons,
    discSum_nil, mul_zero, add_zero]
  rw [stock_count_s0 hπ, stock_count_s1use hπ hrest hζ,
    stock_count_doneUse hπ hζ, Real.one_rpow]
  simp only [stockOwnStartUseLoss, mul_one]
  ring

/-- Closed form for long-term power at `s1hold`. -/
theorem stockOwn_lp_s1hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1hold =
      -Real.logb 2 (stockOwnHoldLoss γh ζ γr η) := by
  rw [stock_lp_s1hold hπ hrest hγh hγr, stockOwn_discSum_s1hold hπ hrest]

/-- Closed form for long-term power at `s1use`. -/
theorem stockOwn_lp_s1use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s1use =
      -Real.logb 2 (stockOwnUseLoss γh ζ γr η) := by
  rw [stock_lp_s1use hπ hrest hγh hγr, stockOwn_discSum_s1use hπ hrest hζ]

/-- The after-power of `hold` at `s0` in closed form. -/
theorem stockOwn_afterPower_s0_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    afterPower stockData (stockLP γh ζ γr η) π .s0 .hold =
      -Real.logb 2 (stockOwnHoldLoss γh ζ γr η) := by
  rw [afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) π stock_nextLaw_s0_hold]
  exact stockOwn_lp_s1hold hπ hrest hγh hγr

/-- The after-power of `use` at `s0` in closed form. -/
theorem stockOwn_afterPower_s0_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    afterPower stockData (stockLP γh ζ γr η) π .s0 .use =
      -Real.logb 2 (stockOwnUseLoss γh ζ γr η) := by
  rw [afterPower_of_nextLaw_pure stockData (stockLP γh ζ γr η) π stock_nextLaw_s0_use]
  exact stockOwn_lp_s1use hπ hrest hζ hγh hγr

/-- The three-date hold loss is the date-zero summand plus the discounted two-date loss. -/
theorem stockOwn_startHoldLoss_eq (γh ζ γr η : ℝ) :
    stockOwnStartHoldLoss γh ζ γr η =
      (1 + γh ^ ζ) ^ (-(η / ζ)) + γr * stockOwnHoldLoss γh ζ γr η := by
  simp only [stockOwnStartHoldLoss, stockOwnHoldLoss]
  ring

/-- The three-date use loss is the date-zero summand plus the discounted two-date loss. -/
theorem stockOwn_startUseLoss_eq (γh ζ γr η : ℝ) :
    stockOwnStartUseLoss γh ζ γr η =
      (1 + γh ^ ζ) ^ (-(η / ζ)) + γr * stockOwnUseLoss γh ζ γr η := by
  simp only [stockOwnStartUseLoss, stockOwnUseLoss]
  ring

/-- The common stock count `1 + γh ^ ζ` is positive for nonnegative `γh`. -/
theorem stockOwn_one_add_rpow_pos (hγh : 0 ≤ γh) : 0 < 1 + γh ^ ζ := by
  have h := Real.rpow_nonneg hγh ζ
  linarith

/-- The two-date hold loss is positive. -/
theorem stockOwn_holdLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockOwnHoldLoss γh ζ γr η := by
  unfold stockOwnHoldLoss
  exact add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (stockOwn_one_add_rpow_pos hγh) _)
    (mul_nonneg hγr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le)

/-- The two-date use loss is positive. -/
theorem stockOwn_useLoss_pos (hγr : 0 ≤ γr) :
    0 < stockOwnUseLoss γh ζ γr η := by
  unfold stockOwnUseLoss
  linarith

/-- The three-date hold loss is positive. -/
theorem stockOwn_startHoldLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockOwnStartHoldLoss γh ζ γr η := by
  unfold stockOwnStartHoldLoss
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (stockOwn_one_add_rpow_pos hγh) _))
    (mul_nonneg (sq_nonneg γr) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le)

/-- The three-date use loss is positive. -/
theorem stockOwn_startUseLoss_pos (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    0 < stockOwnStartUseLoss γh ζ γr η := by
  have h := Real.rpow_pos_of_pos (stockOwn_one_add_rpow_pos (γh := γh) (ζ := ζ) hγh)
    (-(η / ζ))
  have hsq : 0 ≤ γr ^ 2 := sq_nonneg γr
  unfold stockOwnStartUseLoss
  linarith

/-- The two-date hold loss is strictly smaller than the two-date use loss. -/
theorem stockOwn_holdLoss_lt_useLoss (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) :
    stockOwnHoldLoss γh ζ γr η < stockOwnUseLoss γh ζ γr η := by
  have hpow : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
  have hA : 1 < 1 + γh ^ ζ := by linarith
  have hlt : (1 + γh ^ ζ) ^ (-(η / ζ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hA (neg_neg_of_pos hθ)
  have hle : (2 : ℝ) ^ (-(η / ζ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (le_of_lt (neg_neg_of_pos hθ))
  simp only [stockOwnHoldLoss, stockOwnUseLoss]
  nlinarith [mul_le_mul_of_nonneg_left hle hγr]

/-- With positive robot discounting, the pure hold start loss is strictly smaller. -/
theorem stockOwn_startHoldLoss_lt_startUseLoss (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) :
    stockOwnStartHoldLoss γh ζ γr η < stockOwnStartUseLoss γh ζ γr η := by
  rw [stockOwn_startHoldLoss_eq, stockOwn_startUseLoss_eq]
  have h := mul_lt_mul_of_pos_left (stockOwn_holdLoss_lt_useLoss hγh hθ hγr.le) hγr
  linarith

/-- The rest law from `s0` when the date-zero policy purely chooses `hold`. -/
theorem stockOwn_restLaw_s0_hold {π : StockState → FinDist ℝ StockAction}
    (hzero : π .s0 = FinDist.pure .hold)
    (hrest : π .s1hold = FinDist.pure .rest) :
    stockModel.restLaw π stockModel.joint .s0 =
      FinDist.pure [.s1hold, .doneHold] := by
  simp [RoundForm.restLaw, RoundForm.restLawAux, stockModel, RoundForm.stepLaw,
    stockTrans, hzero, hrest, FinDist.bind, FinDist.pure, FinDist.map]

/-- The rest law from `s0` when the date-zero policy purely chooses `use`. -/
theorem stockOwn_restLaw_s0_use {π : StockState → FinDist ℝ StockAction}
    (hzero : π .s0 = FinDist.pure .use)
    (hrest : π .s1use = FinDist.pure .rest) :
    stockModel.restLaw π stockModel.joint .s0 =
      FinDist.pure [.s1use, .doneUse] := by
  simp [RoundForm.restLaw, RoundForm.restLawAux, stockModel, RoundForm.stepLaw,
    stockTrans, hzero, hrest, FinDist.bind, FinDist.pure, FinDist.map]

/-- Long-term power at `s0` on the pure hold trajectory. -/
theorem stockOwn_lp_s0_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hzero : π .s0 = FinDist.pure .hold)
    (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s0 =
      -Real.logb 2 (stockOwnStartHoldLoss γh ζ γr η) := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  have h := paperLP_eq_neg_logb_discSum_of_restLaw_pure γh ζ γr η hγr
    stockModel π (stock_adm hπ) 0 .s0 [.s1hold, .doneHold]
    (stockOwn_restLaw_s0_hold hzero hrest) hpos
  rw [stockOwn_discSum_s0_hold hπ hrest] at h
  simpa [stockLP] using h

/-- Long-term power at `s0` on the pure use trajectory. -/
theorem stockOwn_lp_s0_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hzero : π .s0 = FinDist.pure .use)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (stockLP γh ζ γr η).val stockModel π [0] .s0 =
      -Real.logb 2 (stockOwnStartUseLoss γh ζ γr η) := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  have h := paperLP_eq_neg_logb_discSum_of_restLaw_pure γh ζ γr η hγr
    stockModel π (stock_adm hπ) 0 .s0 [.s1use, .doneUse]
    (stockOwn_restLaw_s0_use hzero hrest) hpos
  rw [stockOwn_discSum_s0_use hπ hrest hζ] at h
  simpa [stockLP] using h

/-- On the pure hold trajectory, `2 ^ (-L(s0))` is exactly the three-date loss. -/
theorem stockOwn_two_rpow_neg_lp_s0_hold {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hzero : π .s0 = FinDist.pure .hold)
    (hrest : π .s1hold = FinDist.pure .rest)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (2 : ℝ) ^ (-((stockLP γh ζ γr η).val stockModel π [0] .s0)) =
      stockOwnStartHoldLoss γh ζ γr η := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  have h := two_rpow_neg_paperLP_of_restLaw_pure γh ζ γr η hγr
    stockModel π (stock_adm hπ) 0 .s0 [.s1hold, .doneHold]
    (stockOwn_restLaw_s0_hold hzero hrest) hpos
  rw [stockOwn_discSum_s0_hold hπ hrest] at h
  simpa [stockLP] using h

/-- On the pure use trajectory, `2 ^ (-L(s0))` is exactly the three-date loss. -/
theorem stockOwn_two_rpow_neg_lp_s0_use {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hzero : π .s0 = FinDist.pure .use)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ)
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    (2 : ℝ) ^ (-((stockLP γh ζ γr η).val stockModel π [0] .s0)) =
      stockOwnStartUseLoss γh ζ γr η := by
  have hpos : ∀ s', 0 < twoRatesCount γh ζ stockModel π 0 s' := fun s' =>
    twoRatesCount_pos γh ζ hγh stockModel π (stock_adm hπ) 0 s'
  have h := two_rpow_neg_paperLP_of_restLaw_pure γh ζ γr η hγr
    stockModel π (stock_adm hπ) 0 .s0 [.s1use, .doneUse]
    (stockOwn_restLaw_s0_use hzero hrest) hpos
  rw [stockOwn_discSum_s0_use hπ hrest hζ] at h
  simpa [stockLP] using h

end SafeAgents.StockChain

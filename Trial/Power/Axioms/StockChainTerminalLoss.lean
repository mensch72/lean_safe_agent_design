import Trial.Power.OwnReference.StockOwnConstants

/-!
# Terminal-inclusive losses for the concrete stock chain

The five-state stock chain includes the loss at its terminal state, whereas
`SafeAgents.TwoRates.roundLoss g θ K V` sums only the dates before `K`.
This module makes that distinction explicit and identifies the two pure
chain trajectories with terminal-inclusive round losses.  In particular,
the chain profiles have terminal counts `2` and `1`, so they are not
`RoundPlan 2` profiles without changing the model.
-/

namespace SafeAgents.TwoRates

open Finset

/-- The round loss including the summand at the terminal date `K`. -/
noncomputable def roundLossThrough (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (K + 1), g ^ t * V t ^ (-θ)

/-- Terminal-inclusive loss is ordinary round loss at the next horizon. -/
theorem roundLossThrough_eq_roundLoss_succ (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundLossThrough g θ K V = roundLoss g θ (K + 1) V := rfl

/-- The exact correction between terminal-inclusive and ordinary round loss. -/
theorem roundLossThrough_eq_roundLoss_add_terminal (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundLossThrough g θ K V = roundLoss g θ K V + g ^ K * V K ^ (-θ) := by
  simp only [roundLossThrough, roundLoss, Finset.sum_range_succ]

end SafeAgents.TwoRates

namespace SafeAgents.StockChain

open SafeAgents SafeAgents.TwoRates

variable {γh ζ γr η : ℝ}

/-- Counts on the pure `s0 → s1hold → doneHold` trajectory, indexed by date. -/
noncomputable def stockChainHoldProfile (γh ζ : ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then 1 + γh ^ ζ
    else if t = 1 then 1 + γh ^ ζ
    else if t = 2 then 2 else 0

/-- Counts on the pure `s0 → s1use → doneUse` trajectory, indexed by date. -/
noncomputable def stockChainUseProfile (γh ζ : ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then 1 + γh ^ ζ
    else if t = 1 then 1
    else if t = 2 then 1 else 0

@[simp] theorem stockChainHoldProfile_zero (γh ζ : ℝ) :
    stockChainHoldProfile γh ζ 0 = 1 + γh ^ ζ := by
  simp [stockChainHoldProfile]

@[simp] theorem stockChainHoldProfile_one (γh ζ : ℝ) :
    stockChainHoldProfile γh ζ 1 = 1 + γh ^ ζ := by
  simp [stockChainHoldProfile]

@[simp] theorem stockChainHoldProfile_two (γh ζ : ℝ) :
    stockChainHoldProfile γh ζ 2 = 2 := by
  simp [stockChainHoldProfile]

@[simp] theorem stockChainUseProfile_zero (γh ζ : ℝ) :
    stockChainUseProfile γh ζ 0 = 1 + γh ^ ζ := by
  simp [stockChainUseProfile]

@[simp] theorem stockChainUseProfile_one (γh ζ : ℝ) :
    stockChainUseProfile γh ζ 1 = 1 := by
  simp [stockChainUseProfile]

@[simp] theorem stockChainUseProfile_two (γh ζ : ℝ) :
    stockChainUseProfile γh ζ 2 = 1 := by
  simp [stockChainUseProfile]

/-- The pure hold trajectory is exactly a terminal-inclusive two-round loss. -/
theorem roundLossThrough_stockChainHoldProfile (γh ζ γr η : ℝ) :
    roundLossThrough γr (η / ζ) 2 (stockChainHoldProfile γh ζ) =
      stockOwnStartHoldLoss γh ζ γr η := by
  simp only [roundLossThrough, Finset.sum_range_succ, stockChainHoldProfile_zero,
    stockChainHoldProfile_one, stockChainHoldProfile_two, stockOwnStartHoldLoss]
  norm_num
  ring

/-- The pure use trajectory is exactly a terminal-inclusive two-round loss. -/
theorem roundLossThrough_stockChainUseProfile (γh ζ γr η : ℝ) :
    roundLossThrough γr (η / ζ) 2 (stockChainUseProfile γh ζ) =
      stockOwnStartUseLoss γh ζ γr η := by
  simp only [roundLossThrough, Finset.sum_range_succ, stockChainUseProfile_zero,
    stockChainUseProfile_one, stockChainUseProfile_two, stockOwnStartUseLoss,
    Real.one_rpow, mul_one]
  ring

/-- The actual hold `discSum` is the terminal-inclusive loss of its count profile. -/
theorem stockOwn_discSum_s0_hold_eq_roundLossThrough {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1hold = FinDist.pure .rest) :
    discSum γr ((.s0 :: .s1hold :: [.doneHold]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        roundLossThrough γr (η / ζ) 2 (stockChainHoldProfile γh ζ) := by
  rw [stockOwn_discSum_s0_hold hπ hrest, roundLossThrough_stockChainHoldProfile]

/-- The actual use `discSum` is the terminal-inclusive loss of its count profile. -/
theorem stockOwn_discSum_s0_use_eq_roundLossThrough {π : StockState → FinDist ℝ StockAction}
    (hπ : IsPolicy stockModel.robotMenu π)
    (hrest : π .s1use = FinDist.pure .rest) (hζ : 0 < ζ) :
    discSum γr ((.s0 :: .s1use :: [.doneUse]).map fun s' =>
      (twoRatesCount γh ζ stockModel π 0 s') ^ (-(η / ζ))) =
        roundLossThrough γr (η / ζ) 2 (stockChainUseProfile γh ζ) := by
  rw [stockOwn_discSum_s0_use hπ hrest hζ, roundLossThrough_stockChainUseProfile]

/-- The hold chain profile cannot be a two-round `RoundPlan`: its terminal count is `2`. -/
theorem not_roundPlan_stockChainHoldProfile (γh ζ a R : ℝ) :
    ¬ RoundPlan 2 a R (stockChainHoldProfile γh ζ) := by
  intro h
  have hterminal := h.1
  rw [stockChainHoldProfile_two] at hterminal
  norm_num at hterminal

/-- The use chain profile cannot be a two-round `RoundPlan`: its terminal count is `1`. -/
theorem not_roundPlan_stockChainUseProfile (γh ζ a R : ℝ) :
    ¬ RoundPlan 2 a R (stockChainUseProfile γh ζ) := by
  intro h
  have hterminal := h.1
  rw [stockChainUseProfile_two] at hterminal
  norm_num at hterminal

end SafeAgents.StockChain

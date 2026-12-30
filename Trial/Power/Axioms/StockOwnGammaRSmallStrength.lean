import Trial.Power.Axioms.TwoRatesStockOwnSmallBeta

/-!
# Uniform small-strength uniqueness and a connected branch in the `γr` slice

For fixed `γh > 0`, `ζ > 0`, `η > 0` and `S = (1 + γh^ζ)^(-(η/ζ))`,
`c = 2^(-(η/ζ))` in `(0, 1)`, the two total trajectory losses are

`stockHoldLoss = S (1 + γr) + c γr^2`,
`stockUseLoss  = S (1 + γr) + γr^2`,

so their difference is `γr (1 - S) + γr^2 (1 - c)`.  This gives a uniform
bound on `(stockUseLoss - stockHoldLoss) / stockHoldLoss` over all `γr ≥ 0`.
The existing small-strength criterion then yields uniqueness for every
`γr ≥ 0`, and the abstract unique-fixed-point selection theorem produces a
continuous, connected branch in the `γr` slice.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open Set Filter
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-! ## The two loss constants -/

/-- The constant `S = (1 + γh^ζ)^(-(η/ζ))` in the loss formulas. -/
noncomputable def stockLossS (γh ζ η : ℝ) : ℝ :=
  (stockStartCount γh ζ) ^ (-(η / ζ))

/-- The constant `c = 2^(-(η/ζ))` in the loss formulas. -/
noncomputable def stockLossC (ζ η : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(η / ζ))

theorem stockLossS_pos (hγh : 0 ≤ γh) : 0 < stockLossS γh ζ η := by
  unfold stockLossS stockStartCount
  have hpow : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh ζ
  have hbase : 0 < 1 + γh ^ ζ := by linarith
  exact Real.rpow_pos_of_pos hbase _

theorem stockLossC_pos (ζ η : ℝ) : 0 < stockLossC ζ η := by
  unfold stockLossC
  exact Real.rpow_pos_of_pos zero_lt_two _

theorem stockLossS_lt_one (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    stockLossS γh ζ η < 1 := by
  unfold stockLossS
  have hbase : 1 < stockStartCount γh ζ := by
    unfold stockStartCount
    have hpow : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg hbase (by linarith)

theorem stockLossC_lt_one (hθ : 0 < η / ζ) : stockLossC ζ η < 1 := by
  unfold stockLossC
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)

/-! ## Exact loss identities -/

/-- The pure-hold loss in terms of `S` and `c`. -/
theorem stockHoldLoss_eq_formula (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η =
      stockLossS γh ζ η * (1 + γr) + stockLossC ζ η * γr ^ 2 := by
  unfold stockHoldLoss stockHoldTailLoss stockLossS stockLossC
  ring

/-- The pure-use loss in terms of `S`. -/
theorem stockUseLoss_eq_formula (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η =
      stockLossS γh ζ η + γr + γr ^ 2 := by
  unfold stockUseLoss stockUseTailLoss stockLossS
  ring

/-- The loss difference in terms of `S` and `c`. -/
theorem stockUseLoss_sub_stockHoldLoss_eq (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 - stockLossS γh ζ η) + γr ^ 2 * (1 - stockLossC ζ η) := by
  rw [stockUseLoss_eq_formula, stockHoldLoss_eq_formula]
  ring

/-! ## Uniform bounds on the relative loss gap -/

/-- The planned uniform bound `(U - H) ≤ ((2 - S - c) / min S c) * H`. -/
theorem stockUseLoss_sub_stockHoldLoss_le_planned
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {γr : ℝ} (hγr : 0 ≤ γr) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      ((2 - stockLossS γh ζ η - stockLossC ζ η) /
        min (stockLossS γh ζ η) (stockLossC ζ η)) * stockHoldLoss γh ζ γr η := by
  set S := stockLossS γh ζ η
  set c := stockLossC ζ η
  have hS0 : 0 < S := stockLossS_pos hγh.le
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
  have hH : stockHoldLoss γh ζ γr η = S * (1 + γr) + c * γr ^ 2 := by
    dsimp [S, c]
    exact stockHoldLoss_eq_formula γh ζ γr η
  have hDelta : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 - S) + γr ^ 2 * (1 - c) := by
    dsimp [S, c]
    exact stockUseLoss_sub_stockHoldLoss_eq γh ζ γr η
  have hHlower : min S c * (1 + γr + γr ^ 2) ≤ stockHoldLoss γh ζ γr η := by
    rw [hH]
    have h1 : min S c * (1 + γr) ≤ S * (1 + γr) :=
      mul_le_mul_of_nonneg_right hmS (by linarith)
    have h2 : min S c * γr ^ 2 ≤ c * γr ^ 2 :=
      mul_le_mul_of_nonneg_right hmc (sq_nonneg γr)
    nlinarith
  have hquad : γr * (1 - S) + γr ^ 2 * (1 - c) ≤
      (2 - S - c) * (1 + γr + γr ^ 2) := by
    have h2eq : 2 - S - c = (1 - S) + (1 - c) := by ring
    rw [h2eq]
    have hle1 : 1 + γr + γr ^ 2 - γr = 1 + γr ^ 2 := by ring
    have hle2 : 1 + γr + γr ^ 2 - γr ^ 2 = 1 + γr := by ring
    have hgr1 : γr ≤ 1 + γr + γr ^ 2 := by linarith [sq_nonneg γr]
    have hgr2 : γr ^ 2 ≤ 1 + γr + γr ^ 2 := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hgr1 hS1
    have hm2 := mul_le_mul_of_nonneg_left hgr2 hc1
    nlinarith
  have hmul : min S c * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      min S c * ((2 - S - c) * (1 + γr + γr ^ 2)) := by
    rw [hDelta]
    exact mul_le_mul_of_nonneg_left hquad hm0.le
  have hcoef : 0 ≤ 2 - S - c := by
    have h2eq : 2 - S - c = (1 - S) + (1 - c) := by ring
    rw [h2eq]
    linarith
  have hsecond : min S c * ((2 - S - c) * (1 + γr + γr ^ 2)) ≤
      (2 - S - c) * stockHoldLoss γh ζ γr η := by
    calc
      min S c * ((2 - S - c) * (1 + γr + γr ^ 2))
          = (2 - S - c) * (min S c * (1 + γr + γr ^ 2)) := by ring
      _ ≤ (2 - S - c) * stockHoldLoss γh ζ γr η :=
        mul_le_mul_of_nonneg_left hHlower hcoef
  have hkey : min S c * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      (2 - S - c) * stockHoldLoss γh ζ γr η := hmul.trans hsecond
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  have hcomm : (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) * min S c =
      min S c * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) := by ring
  rw [hcomm]
  exact hkey

/-- The sharper uniform bound `(U - H) ≤ max ((1-S)/S) ((1-c)/c) * H`. -/
theorem stockUseLoss_sub_stockHoldLoss_le_sharp
    (hγh : 0 < γh) (hθ : 0 < η / ζ) {γr : ℝ} (hγr : 0 ≤ γr) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      (max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
        ((1 - stockLossC ζ η) / stockLossC ζ η)) * stockHoldLoss γh ζ γr η := by
  set S := stockLossS γh ζ η
  set c := stockLossC ζ η
  have hS0 : 0 < S := stockLossS_pos hγh.le
  have hc0 : 0 < c := stockLossC_pos ζ η
  have hS1 : 0 ≤ 1 - S := by
    have := stockLossS_lt_one (η := η) hγh hθ
    dsimp [S]
    linarith
  have hc1 : 0 ≤ 1 - c := by
    have := stockLossC_lt_one (ζ := ζ) (η := η) hθ
    dsimp [c]
    linarith
  set K := max ((1 - S) / S) ((1 - c) / c)
  have hKS : (1 - S) / S ≤ K := le_max_left _ _
  have hKc : (1 - c) / c ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := le_trans (div_nonneg hS1 hS0.le) hKS
  have hSle : 1 - S ≤ K * S := by
    have := (div_le_iff₀ hS0).1 hKS
    linarith
  have hcle : 1 - c ≤ K * c := by
    have := (div_le_iff₀ hc0).1 hKc
    linarith
  have hDelta : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 - S) + γr ^ 2 * (1 - c) := by
    dsimp [S, c]
    exact stockUseLoss_sub_stockHoldLoss_eq γh ζ γr η
  have hH : stockHoldLoss γh ζ γr η = S * (1 + γr) + c * γr ^ 2 := by
    dsimp [S, c]
    exact stockHoldLoss_eq_formula γh ζ γr η
  have hstep1 : γr * (1 - S) ≤ γr * (K * S) :=
    mul_le_mul_of_nonneg_left hSle hγr
  have hstep2 : γr ^ 2 * (1 - c) ≤ γr ^ 2 * (K * c) :=
    mul_le_mul_of_nonneg_left hcle (sq_nonneg γr)
  have hcombine : γr * (1 - S) + γr ^ 2 * (1 - c) ≤
      K * (S * γr + c * γr ^ 2) := by
    have heq : γr * (K * S) + γr ^ 2 * (K * c) = K * (S * γr + c * γr ^ 2) := by ring
    rw [← heq]
    linarith
  have hHL : S * γr + c * γr ^ 2 ≤ stockHoldLoss γh ζ γr η := by
    rw [hH]
    have : 0 ≤ S := hS0.le
    nlinarith [mul_nonneg hS0.le hγr]
  have hfinal : K * (S * γr + c * γr ^ 2) ≤ K * stockHoldLoss γh ζ γr η :=
    mul_le_mul_of_nonneg_left hHL hK0
  rw [hDelta]
  exact hcombine.trans hfinal

/-- The sharp constant is no larger than the planned constant. -/
theorem sharp_le_planned (hγh : 0 < γh) (hθ : 0 < η / ζ) :
    max ((1 - stockLossS γh ζ η) / stockLossS γh ζ η)
        ((1 - stockLossC ζ η) / stockLossC ζ η) ≤
      (2 - stockLossS γh ζ η - stockLossC ζ η) /
        min (stockLossS γh ζ η) (stockLossC ζ η) := by
  set S := stockLossS γh ζ η
  set c := stockLossC ζ η
  have hS0 : 0 < S := stockLossS_pos hγh.le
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
  have h2 : 2 - S - c = (1 - S) + (1 - c) := by ring
  have hfirst : (1 - S) / S ≤ (2 - S - c) / min S c := by
    rw [div_le_div_iff₀ hS0 hm0]
    -- (1 - S) * min S c ≤ (2 - S - c) * S
    have hmul : (1 - S) * min S c ≤ (1 - S) * S :=
      mul_le_mul_of_nonneg_left hmS hS1
    have hright : (1 - S) * S ≤ (2 - S - c) * S := by
      apply mul_le_mul_of_nonneg_right ?_ hS0.le
      rw [h2]
      linarith
    exact hmul.trans hright
  have hsecond : (1 - c) / c ≤ (2 - S - c) / min S c := by
    rw [div_le_div_iff₀ hc0 hm0]
    have hmul : (1 - c) * min S c ≤ (1 - c) * c :=
      mul_le_mul_of_nonneg_left hmc hc1
    have hright : (1 - c) * c ≤ (2 - S - c) * c := by
      apply mul_le_mul_of_nonneg_right ?_ hc0.le
      rw [h2]
      linarith
    exact hmul.trans hright
  exact max_le hfirst hsecond

end SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

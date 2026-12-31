import Trial.Power.OwnReference.LossRatioExplicitSharpnessEight

/-!
# An actual stock-slice sharpness witness at `γh = 2`, `ζ = η = 3`

In this slice the two loss constants are again `S = 1/9` and `c = 1/2`,
but the stock parameters differ from the merged `γh = 8`, `ζ = η = 1`
instance.  The sharp loss-ratio peak is `γr = 2/3`, with value two.  We
transfer the exact quadratic remainder to the actual stock losses and
record equality, strictness, sharpness, and the endpoint uniqueness regime.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitStockLossRatioSharpnessTwoThree

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak
open SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessEight

/-- The first loss constant in the slice `γh = 2`, `ζ = η = 3`. -/
theorem stockLossS_two_three_three : stockLossS 2 3 3 = 1 / 9 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_natCast, Real.rpow_neg_one]

/-- The second loss constant in the slice `ζ = η = 3`. -/
theorem stockLossC_three_three : stockLossC 3 3 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- The actual stock loss ratio reduces to the sharp quadratic ratio. -/
theorem stockOwnLossRatio_two_three_three (γr : ℝ) :
    stockOwnLossRatio 2 3 γr 3 = quadraticLossRatio (1 / 9) (1 / 2) γr := by
  rw [stockOwnLossRatio_eq_quadraticLossRatio, stockLossS_two_three_three,
    stockLossC_three_three]

/-- The pure hold loss at the sharpness point is `11/27`. -/
theorem stockHoldLoss_two_three_two_thirds_three :
    stockHoldLoss 2 3 (2 / 3) 3 = 11 / 27 := by
  rw [stockHoldLoss_eq_formula, stockLossS_two_three_three, stockLossC_three_three]
  norm_num

/-- The pure use loss at the sharpness point is `11/9`. -/
theorem stockUseLoss_two_three_two_thirds_three :
    stockUseLoss 2 3 (2 / 3) 3 = 11 / 9 := by
  rw [stockUseLoss_eq_formula, stockLossS_two_three_three]
  norm_num

/-- The exact constant two bounds the actual stock loss gap in this slice. -/
theorem stockUseLoss_sub_stockHoldLoss_le_two_two_three_three (γr : ℝ) :
    stockUseLoss 2 3 γr 3 - stockHoldLoss 2 3 γr 3 ≤
      2 * stockHoldLoss 2 3 γr 3 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_two_three_three, stockLossC_three_three]
  exact loss_gap_le_two_one_ninth_one_half γr

/-- Equality for the actual stock losses occurs at `γr = 2/3`. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_two_two_three_two_thirds :
    stockUseLoss 2 3 (2 / 3) 3 - stockHoldLoss 2 3 (2 / 3) 3 =
      2 * stockHoldLoss 2 3 (2 / 3) 3 := by
  rw [stockUseLoss_two_three_two_thirds_three, stockHoldLoss_two_three_two_thirds_three]
  norm_num

/-- The actual stock loss bound has no other equality point. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_two_iff_two_three_three {γr : ℝ} :
    stockUseLoss 2 3 γr 3 - stockHoldLoss 2 3 γr 3 =
        2 * stockHoldLoss 2 3 γr 3 ↔ γr = 2 / 3 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_two_three_three, stockLossC_three_three]
  exact loss_gap_eq_two_iff_one_ninth_one_half

/-- Away from the peak, the actual stock loss bound is strict. -/
theorem stockUseLoss_sub_stockHoldLoss_lt_two_two_three_three {γr : ℝ}
    (hγr : γr ≠ 2 / 3) :
    stockUseLoss 2 3 γr 3 - stockHoldLoss 2 3 γr 3 <
      2 * stockHoldLoss 2 3 γr 3 := by
  have h := optimalLossRatio_sub_gap_one_ninth_one_half γr
  have hsquare : 0 < (γr - 2 / 3) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hγr)
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_two_three_three, stockLossC_three_three]
  nlinarith

/-- The actual stock loss ratio attains two at the peak. -/
theorem stockOwnLossRatio_two_three_two_thirds_three :
    stockOwnLossRatio 2 3 (2 / 3) 3 = 2 := by
  rw [stockOwnLossRatio_two_three_three,
    quadraticLossRatio_one_ninth_one_half_two_thirds]

/-- On nonnegative discounts, the actual stock loss ratio is at most two. -/
theorem stockOwnLossRatio_le_two_two_three_three {γr : ℝ} (hγr : 0 ≤ γr) :
    stockOwnLossRatio 2 3 γr 3 ≤ 2 := by
  rw [stockOwnLossRatio, div_le_iff₀ (stockHoldLoss_pos (by norm_num) hγr)]
  exact stockUseLoss_sub_stockHoldLoss_le_two_two_three_three γr

/-- Equality of the actual stock loss ratio with two characterises the peak. -/
theorem stockOwnLossRatio_eq_two_iff_two_three_three {γr : ℝ} (hγr : 0 ≤ γr) :
    stockOwnLossRatio 2 3 γr 3 = 2 ↔ γr = 2 / 3 := by
  rw [stockOwnLossRatio, div_eq_iff (stockHoldLoss_pos (by norm_num) hγr).ne']
  exact stockUseLoss_sub_stockHoldLoss_eq_two_iff_two_three_three

/-- Away from the peak, the nonnegative actual stock loss ratio is below two. -/
theorem stockOwnLossRatio_lt_two_of_ne_two_three_three {γr : ℝ}
    (hγr : 0 ≤ γr) (hne : γr ≠ 2 / 3) :
    stockOwnLossRatio 2 3 γr 3 < 2 := by
  rw [stockOwnLossRatio, div_lt_iff₀ (stockHoldLoss_pos (by norm_num) hγr)]
  exact stockUseLoss_sub_stockHoldLoss_lt_two_two_three_three hne

/-- Two is the least uniform constant for the actual stock loss gap here. -/
theorem two_le_of_forall_stockLoss_bound_two_three_three {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss 2 3 γr 3 - stockHoldLoss 2 3 γr 3 ≤
        R * stockHoldLoss 2 3 γr 3) :
    2 ≤ R := by
  have hH : 0 < stockHoldLoss 2 3 (2 / 3) 3 :=
    stockHoldLoss_pos (by norm_num) (by norm_num)
  have hh := h (2 / 3) (by norm_num)
  rw [stockUseLoss_sub_stockHoldLoss_eq_two_two_three_two_thirds] at hh
  exact le_of_mul_le_mul_right hh hH

/-- Two is also the least uniform bound for the actual stock loss ratio. -/
theorem two_le_of_forall_stockOwnLossRatio_bound_two_three_three {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr → stockOwnLossRatio 2 3 γr 3 ≤ R) :
    2 ≤ R := by
  have h' := h (2 / 3) (by norm_num)
  rwa [stockOwnLossRatio_two_three_two_thirds_three] at h'

/-- The exact uniform small-strength criterion in this slice is precisely
`β ≤ 2 log 2`. -/
theorem smallBeta_uniform_criterion_iff_two_three_three {β : ℝ} :
    β * uniformLossRatio (stockLossS 2 3 3) (stockLossC 3 3) ≤
        4 * Real.log 2 ↔ β ≤ 2 * Real.log 2 := by
  rw [stockLossS_two_three_three, stockLossC_three_three,
    uniformLossRatio_one_ninth_one_half]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> intro h <;> nlinarith

/-- At the endpoint `β = 2 log 2`, every nonnegative discount fibre in this
actual stock slice has a unique own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_two_three_two_log_two (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint 2 3 (γr : ℝ) 3 (2 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact smallBeta_uniform_criterion_iff_two_three_three.mpr le_rfl

/-- The same endpoint regime gives the full connected `γr` component projection. -/
theorem fst_connectedComponentIn_stockOwnSγr_two_three_two_log_two :
    Prod.fst '' connectedComponentIn
      (stockOwnSγr (2 * Real.log 2) 2 3 3)
      (0, stockLogistic ((2 * Real.log 2) * stockHoldAfter 2 3 0 3)) =
        Set.Ici 0 := by
  apply fst_connectedComponentIn_stockOwnSγr_of_small_beta_uniform
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact smallBeta_uniform_criterion_iff_two_three_three.mpr le_rfl

end SafeAgents.StockChain.OwnFixedPoint.ExplicitStockLossRatioSharpnessTwoThree

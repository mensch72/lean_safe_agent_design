import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# An explicit sharp loss-ratio witness in the `γh = 8` unit slice

Here `S = 1/9` and `c = 1/2`.  The quadratic loss ratio has its unique
maximum at `γr = 2/3`, where its value is exactly two.  The square remainder
below proves both the bound and its equality case; evaluation at the peak
proves that no smaller uniform constant is possible.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessEight

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The first loss constant in the slice `γh = 8`, `ζ = η = 1`. -/
theorem stockLossS_eight_one_one : stockLossS 8 1 1 = 1 / 9 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The second loss constant in the unit slice. -/
theorem stockLossC_one_one_eight : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- The positive stationary point for `S = 1/9`, `c = 1/2` is `2/3`. -/
theorem lossPeakGamma_one_ninth_one_half :
    lossPeakGamma (1 / 9) (1 / 2) = 2 / 3 := by
  have hsqrt : Real.sqrt (121 / 2916 : ℝ) = 11 / 54 := by
    rw [show (121 / 2916 : ℝ) = (11 / 54) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for `S = 1/9`, `c = 1/2` is two. -/
theorem optimalLossRatio_one_ninth_one_half :
    optimalLossRatio (1 / 9) (1 / 2) = 2 := by
  rw [optimalLossRatio, lossPeakGamma_one_ninth_one_half]
  norm_num

/-- The combined uniform loss ratio in this regime is also two. -/
theorem uniformLossRatio_one_ninth_one_half :
    uniformLossRatio (1 / 9) (1 / 2) = 2 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (1 / 9 : ℝ) < 1 / 2),
    optimalLossRatio_one_ninth_one_half]

/-- At `γ = 2/3`, the quadratic loss ratio attains the value two. -/
theorem quadraticLossRatio_one_ninth_one_half_two_thirds :
    quadraticLossRatio (1 / 9) (1 / 2) (2 / 3) = 2 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this instance. -/
theorem optimalLossRatio_sub_gap_one_ninth_one_half (γ : ℝ) :
    2 * ((1 / 9) * (1 + γ) + (1 / 2) * γ ^ 2) -
        (γ * (1 - 1 / 9) + γ ^ 2 * (1 - 1 / 2)) =
      (1 / 2) * (γ - 2 / 3) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_two_one_ninth_one_half (γ : ℝ) :
    γ * (1 - 1 / 9) + γ ^ 2 * (1 - 1 / 2) ≤
      2 * ((1 / 9) * (1 + γ) + (1 / 2) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_ninth_one_half γ
  nlinarith [sq_nonneg (γ - 2 / 3)]

/-- Equality in the explicit bound holds exactly at `γ = 2/3`. -/
theorem loss_gap_eq_two_iff_one_ninth_one_half {γ : ℝ} :
    γ * (1 - 1 / 9) + γ ^ 2 * (1 - 1 / 2) =
        2 * ((1 / 9) * (1 + γ) + (1 / 2) * γ ^ 2) ↔ γ = 2 / 3 := by
  have h := optimalLossRatio_sub_gap_one_ninth_one_half γ
  constructor
  · intro heq
    have hsquare : (γ - 2 / 3) ^ 2 = 0 := by nlinarith
    have hzero : γ - 2 / 3 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- No constant below two bounds this quadratic loss gap uniformly. -/
theorem two_le_of_forall_loss_gap_bound_one_ninth_one_half {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 1 / 9) + γ ^ 2 * (1 - 1 / 2) ≤
        R * ((1 / 9) * (1 + γ) + (1 / 2) * γ ^ 2)) :
    2 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (1 / 9 : ℝ)) (c := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_one_ninth_one_half] at h'

/-- The actual stock loss ratio in the `γh = 8` unit slice is the quadratic
ratio with `S = 1/9` and `c = 1/2`. -/
theorem stockOwnLossRatio_eight_one_one (γr : ℝ) :
    stockOwnLossRatio 8 1 γr 1 = quadraticLossRatio (1 / 9) (1 / 2) γr := by
  rw [stockOwnLossRatio_eq_quadraticLossRatio, stockLossS_eight_one_one,
    stockLossC_one_one_eight]

/-- The pure hold loss at the sharpness point is `11/27`. -/
theorem stockHoldLoss_eight_one_two_thirds_one :
    stockHoldLoss 8 1 (2 / 3) 1 = 11 / 27 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The pure use loss at the sharpness point is `11/9`. -/
theorem stockUseLoss_eight_one_two_thirds_one :
    stockUseLoss 8 1 (2 / 3) 1 = 11 / 9 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The exact constant two bounds the actual stock loss gap in this slice. -/
theorem stockUseLoss_sub_stockHoldLoss_le_two_eight_one_one {γr : ℝ}
    (_hγr : 0 ≤ γr) :
    stockUseLoss 8 1 γr 1 - stockHoldLoss 8 1 γr 1 ≤
      2 * stockHoldLoss 8 1 γr 1 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_eight_one_one, stockLossC_one_one_eight]
  exact loss_gap_le_two_one_ninth_one_half γr

/-- Equality for the actual stock losses occurs at `γr = 2/3`. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_two_eight_one_two_thirds :
    stockUseLoss 8 1 (2 / 3) 1 - stockHoldLoss 8 1 (2 / 3) 1 =
      2 * stockHoldLoss 8 1 (2 / 3) 1 := by
  rw [stockUseLoss_eight_one_two_thirds_one, stockHoldLoss_eight_one_two_thirds_one]
  norm_num

/-- The actual stock loss bound has no other equality point. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_two_iff_eight_one_one {γr : ℝ} :
    stockUseLoss 8 1 γr 1 - stockHoldLoss 8 1 γr 1 =
        2 * stockHoldLoss 8 1 γr 1 ↔ γr = 2 / 3 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_eight_one_one, stockLossC_one_one_eight]
  exact loss_gap_eq_two_iff_one_ninth_one_half

/-- Two is the least uniform constant for the actual stock loss gap in the
`γh = 8` unit slice. -/
theorem two_le_of_forall_stockLoss_bound_eight_one_one {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss 8 1 γr 1 - stockHoldLoss 8 1 γr 1 ≤
        R * stockHoldLoss 8 1 γr 1) :
    2 ≤ R := by
  have h' := uniformLossRatio_stock_le_of_forall
    (γh := (8 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (R := R)
    (by norm_num) (by norm_num) h
  rw [stockLossS_eight_one_one, stockLossC_one_one_eight,
    uniformLossRatio_one_ninth_one_half] at h'
  exact h'

/-- The exact uniform small-strength criterion in this slice is precisely
`β ≤ 2 log 2`. -/
theorem smallBeta_uniform_criterion_iff_eight {β : ℝ} :
    β * uniformLossRatio (stockLossS 8 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 ↔ β ≤ 2 * Real.log 2 := by
  rw [stockLossS_eight_one_one, stockLossC_one_one_eight,
    uniformLossRatio_one_ninth_one_half]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> intro h <;> nlinarith

/-- At the endpoint `β = 2 log 2`, every nonnegative discount fibre in the
`γh = 8` unit slice still has a unique own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_eight_two_log_two (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint 8 1 (γr : ℝ) 1 (2 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact smallBeta_uniform_criterion_iff_eight.mpr le_rfl

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessEight

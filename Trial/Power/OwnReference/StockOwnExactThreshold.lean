import Trial.Power.OwnReference.StockOwnImprovedThreshold

/-!
# The exact uniform loss-ratio bound

For `0 < S < c < 1`, the loss gap and hold loss are
`N γ = γ * (1 - S) + γ² * (1 - c)` and
`D γ = S * (1 + γ) + c * γ²`.  This file computes the exact maximum of
`N γ / D γ` over `γ ≥ 0`.  The maximiser is the positive root of
`(c - S) * γ² = 2 * S * (1 - c) * γ + S * (1 - S)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExactThreshold

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.SharperThreshold
open Set Filter
open scoped Topology

/-- The unique positive stationary point of the loss-gap ratio. -/
noncomputable def lossPeakGamma (S c : ℝ) : ℝ :=
  (S * (1 - c) + Real.sqrt
    (S * (S * (1 - c) ^ 2 + (1 - S) * (c - S)))) / (c - S)

/-- The exact uniform upper bound for the loss-gap ratio. -/
noncomputable def optimalLossRatio (S c : ℝ) : ℝ :=
  let t := lossPeakGamma S c
  ((1 - S) + 2 * (1 - c) * t) / (S + 2 * c * t)

variable {S c : ℝ}

theorem lossPeakGamma_pos (hS : 0 < S) (hS1 : S < 1)
    (_hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    0 < lossPeakGamma S c := by
  have ha : 0 < 1 - S := sub_pos.mpr hS1
  have hb : 0 < 1 - c := sub_pos.mpr hc1
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hK : 0 < S * (1 - c) ^ 2 + (1 - S) * (c - S) := by positivity
  have hsqrt : 0 < Real.sqrt (S * (S * (1 - c) ^ 2 + (1 - S) * (c - S))) :=
    Real.sqrt_pos.mpr (mul_pos hS hK)
  unfold lossPeakGamma
  exact div_pos (add_pos (mul_pos hS hb) hsqrt) hd

theorem lossPeakGamma_spec (hS : 0 < S) (hS1 : S < 1)
    (_hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    (c - S) * (lossPeakGamma S c) ^ 2 =
      2 * S * (1 - c) * lossPeakGamma S c + S * (1 - S) := by
  have ha : 0 < 1 - S := sub_pos.mpr hS1
  have hb : 0 < 1 - c := sub_pos.mpr hc1
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hK : 0 < S * (1 - c) ^ 2 + (1 - S) * (c - S) := by positivity
  have hsqrt : (Real.sqrt
      (S * (S * (1 - c) ^ 2 + (1 - S) * (c - S)))) ^ 2 =
      S * (S * (1 - c) ^ 2 + (1 - S) * (c - S)) :=
    Real.sq_sqrt (mul_nonneg hS.le hK.le)
  unfold lossPeakGamma
  field_simp [ne_of_gt hd]
  ring_nf at hsqrt ⊢
  nlinarith [hsqrt]

theorem optimalLossRatio_denom_pos (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    0 < S + 2 * c * lossPeakGamma S c := by
  have ht := lossPeakGamma_pos hS hS1 hc hc1 hsc
  positivity

theorem optimalLossRatio_mul_c_sub (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    optimalLossRatio S c * c - (1 - c) =
      (c - S) / (S + 2 * c * lossPeakGamma S c) := by
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  unfold optimalLossRatio
  dsimp only
  field_simp [ne_of_gt hden]
  ring

theorem optimalLossRatio_mul_hold_eq (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    optimalLossRatio S c *
        (S * (1 + lossPeakGamma S c) + c * (lossPeakGamma S c) ^ 2) =
      lossPeakGamma S c * (1 - S) + (lossPeakGamma S c) ^ 2 * (1 - c) := by
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  have hroot := lossPeakGamma_spec hS hS1 hc hc1 hsc
  unfold optimalLossRatio
  dsimp only
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hden)]
  nlinarith [hroot]

theorem optimalLossRatio_mul_deriv_eq (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    optimalLossRatio S c * (S + 2 * c * lossPeakGamma S c) =
      (1 - S) + 2 * (1 - c) * lossPeakGamma S c := by
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  unfold optimalLossRatio
  dsimp only
  exact div_mul_cancel₀ _ (ne_of_gt hden)

/-- At the optimal ratio, the remaining quadratic is an exact square. -/
theorem optimalLossRatio_sub_gap_eq_sq (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) (γ : ℝ) :
    optimalLossRatio S c * (S * (1 + γ) + c * γ ^ 2) -
        (γ * (1 - S) + γ ^ 2 * (1 - c)) =
      (optimalLossRatio S c * c - (1 - c)) *
        (γ - lossPeakGamma S c) ^ 2 := by
  have hvalue := optimalLossRatio_mul_hold_eq hS hS1 hc hc1 hsc
  have hderiv := optimalLossRatio_mul_deriv_eq hS hS1 hc hc1 hsc
  linear_combination hvalue + (γ - lossPeakGamma S c) * hderiv

/-- The exact optimal ratio bounds the loss gap for every real `γ`. -/
theorem loss_gap_le_optimalLossRatio (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) (γ : ℝ) :
    γ * (1 - S) + γ ^ 2 * (1 - c) ≤
      optimalLossRatio S c * (S * (1 + γ) + c * γ ^ 2) := by
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  have hA : 0 ≤ optimalLossRatio S c * c - (1 - c) := by
    rw [optimalLossRatio_mul_c_sub hS hS1 hc hc1 hsc]
    exact (div_pos hd hden).le
  have hsquare := mul_nonneg hA (sq_nonneg (γ - lossPeakGamma S c))
  have hid := optimalLossRatio_sub_gap_eq_sq hS hS1 hc hc1 hsc γ
  linarith

/-- No smaller constant can bound the loss gap uniformly: equality occurs at
`lossPeakGamma S c`. -/
theorem optimalLossRatio_le_of_forall (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - S) + γ ^ 2 * (1 - c) ≤ R * (S * (1 + γ) + c * γ ^ 2)) :
    optimalLossRatio S c ≤ R := by
  have ht := lossPeakGamma_pos hS hS1 hc hc1 hsc
  have hD : 0 < S * (1 + lossPeakGamma S c) + c * (lossPeakGamma S c) ^ 2 := by
    positivity
  apply le_of_mul_le_mul_right ?_ hD
  calc
    optimalLossRatio S c *
        (S * (1 + lossPeakGamma S c) + c * (lossPeakGamma S c) ^ 2) =
        lossPeakGamma S c * (1 - S) + (lossPeakGamma S c) ^ 2 * (1 - c) :=
      optimalLossRatio_mul_hold_eq hS hS1 hc hc1 hsc
    _ ≤ R * (S * (1 + lossPeakGamma S c) + c * (lossPeakGamma S c) ^ 2) :=
      h _ ht.le

/-- In the concrete `S = 1/4`, `c = 1/2` case the maximiser is `3/2`. -/
theorem lossPeakGamma_one_quarter_one_half :
    lossPeakGamma (1 / 4) (1 / 2) = 3 / 2 := by
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal ratio in the concrete case is `9/7`. -/
theorem optimalLossRatio_one_quarter_one_half :
    optimalLossRatio (1 / 4) (1 / 2) = 9 / 7 := by
  rw [optimalLossRatio, lossPeakGamma_one_quarter_one_half]
  norm_num

/-- The exact loss-gap bound in the concrete `γh = 3`, `ζ = η = 1` slice. -/
theorem stockUseLoss_sub_stockHoldLoss_le_exact_three_one_one {γr : ℝ}
    (_hγr : 0 ≤ γr) :
    stockUseLoss 3 1 γr 1 - stockHoldLoss 3 1 γr 1 ≤
      (9 / 7) * stockHoldLoss 3 1 γr 1 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_three_one_one, stockLossC_one_one]
  nlinarith [sq_nonneg (2 * γr - 3)]

/-- Equality in the exact concrete bound occurs at `γr = 3/2`. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_exact_three_one_one :
    stockUseLoss 3 1 (3 / 2) 1 - stockHoldLoss 3 1 (3 / 2) 1 =
      (9 / 7) * stockHoldLoss 3 1 (3 / 2) 1 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_three_one_one, stockLossC_one_one]
  norm_num

/-- The concrete constant `9/7` is sharp for the actual stock losses. -/
theorem nine_sevenths_le_of_stockLoss_bound_three_one_one {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss 3 1 γr 1 - stockHoldLoss 3 1 γr 1 ≤
        R * stockHoldLoss 3 1 γr 1) :
    9 / 7 ≤ R := by
  have hH : 0 < stockHoldLoss 3 1 (3 / 2) 1 :=
    stockHoldLoss_pos (by norm_num) (by norm_num)
  have hh := h (3 / 2) (by norm_num)
  rw [stockUseLoss_sub_stockHoldLoss_eq_exact_three_one_one] at hh
  exact le_of_mul_le_mul_right hh hH

/-- The preceding improved estimate is strictly weaker than the exact bound. -/
theorem improvedLossRatio_not_sharp_three_one_one :
    9 / 7 < improvedLossRatio (stockLossS 3 1 1) (stockLossC 1 1) := by
  rw [stockLossS_three_one_one, stockLossC_one_one,
    improvedLossRatio_one_quarter_one_half]
  norm_num


/-- The exact ratio is no larger than the preceding improved ratio. -/
theorem optimalLossRatio_le_improvedLossRatio (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    optimalLossRatio S c ≤ improvedLossRatio S c := by
  apply optimalLossRatio_le_of_forall hS hS1 hc hc1 hsc
  intro γ hγ
  exact loss_gap_le_improvedLossRatio hS hS1 hc hsc hγ

/-- The exact optimal ratio applies to the actual own-reference stock losses. -/
theorem stockUseLoss_sub_stockHoldLoss_le_optimal
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) {γr : ℝ}
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
        stockHoldLoss γh ζ γr η := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula]
  exact loss_gap_le_optimalLossRatio (stockLossS_pos hγh.le)
    (stockLossS_lt_one hγh hθ) (stockLossC_pos ζ η)
    (stockLossC_lt_one hθ) hsc γr

/-- Existence and uniqueness for every nonnegative `γr` under the exact
uniform small-strength bound. -/
theorem stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_optimal
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2)
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ (γr : ℝ) η β x := by
  have hr : 0 ≤ (γr : ℝ) := γr.property
  have hΔ := stockUseLoss_sub_stockHoldLoss_le_optimal
    hγh hθ (γr := (γr : ℝ)) hsc
  have hH : 0 < stockHoldLoss γh ζ (γr : ℝ) η :=
    stockHoldLoss_pos hγh.le hr
  have hmain : β * (stockUseLoss γh ζ (γr : ℝ) η -
      stockHoldLoss γh ζ (γr : ℝ) η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ (γr : ℝ) η := by
    calc
      β * (stockUseLoss γh ζ (γr : ℝ) η - stockHoldLoss γh ζ (γr : ℝ) η) ≤
          β * (optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
            stockHoldLoss γh ζ (γr : ℝ) η) :=
        mul_le_mul_of_nonneg_left hΔ hβ
      _ = (β * optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η)) *
            stockHoldLoss γh ζ (γr : ℝ) η := by ring
      _ ≤ (4 * Real.log 2) * stockHoldLoss γh ζ (γr : ℝ) η :=
        mul_le_mul_of_nonneg_right hsmall hH.le
  exact existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hr hβ hmain

/-- Under the exact bound, the subtype-valued map has a unique fixed point in
every `γr` fibre. -/
theorem gammaRMap_existsUnique_of_small_beta_optimal
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y := by
  intro γr
  obtain ⟨x, hx, hxu⟩ :=
    stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_optimal
      hγh hζ hθ hβ hsc hsmall γr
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

/-- **Exact small-strength `γr` homotopy.**  Under the exact uniform ratio
bound, the component through the zero-discount fixed point projects onto
`[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_small_beta_optimal
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * optimalLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  have hunique := gammaRMap_existsUnique_of_small_beta_optimal
    hγh hζ hθ hβ hsc hsmall
  have hx₀ : stockOwnFixedPoint γh ζ 0 η β
      (stockLogistic (β * stockHoldAfter γh ζ 0 η)) :=
    stockOwnFixedPoint_zero_discount hγh hθ β
  have hx₀half : 1 / 2 ≤ stockLogistic (β * stockHoldAfter γh ζ 0 η) :=
    stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀
  have hx₀1 : stockLogistic (β * stockHoldAfter γh ζ 0 η) ≤ 1 :=
    (stockOwnFixedPoint_bounds hx₀).2.le
  exact fst_connectedComponentIn_stockOwnSγr_of_unique γh ζ η β hγh hζ hθ hβ
    hunique hx₀ hx₀half hx₀1

/-- At `β = 2 * log 2`, the preceding improved uniform hypothesis fails in
the concrete `γh = 3`, `ζ = η = 1` slice. -/
theorem improved_threshold_fails_two_log_two :
    ¬ (2 * Real.log 2) *
      improvedLossRatio (stockLossS 3 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 := by
  rw [stockLossS_three_one_one, stockLossC_one_one,
    improvedLossRatio_one_quarter_one_half]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- At `β = 2 * log 2`, the exact uniform hypothesis holds in that slice. -/
theorem optimal_threshold_holds_two_log_two :
    (2 * Real.log 2) *
      optimalLossRatio (stockLossS 3 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 := by
  rw [stockLossS_three_one_one, stockLossC_one_one,
    optimalLossRatio_one_quarter_one_half]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- A concrete uniqueness regime not covered by the preceding improved
criterion. -/
theorem existsUnique_stockOwnFixedPoint_two_log_two (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint 3 1 (γr : ℝ) 1 (2 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_optimal
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  · rw [stockLossS_three_one_one, stockLossC_one_one]
    norm_num
  · exact optimal_threshold_holds_two_log_two

/-- The same new regime gives the full connected `γr` component projection. -/
theorem fst_connectedComponentIn_stockOwnSγr_two_log_two :
    Prod.fst '' connectedComponentIn
      (stockOwnSγr (2 * Real.log 2) 3 1 1)
      (0, stockLogistic ((2 * Real.log 2) * stockHoldAfter 3 1 0 1)) =
        Set.Ici 0 := by
  apply fst_connectedComponentIn_stockOwnSγr_of_small_beta_optimal
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  · rw [stockLossS_three_one_one, stockLossC_one_one]
    norm_num
  · exact optimal_threshold_holds_two_log_two

end SafeAgents.StockChain.OwnFixedPoint.ExactThreshold

import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# An explicit asymptotic sharpness witness on the loss-ratio boundary

At `S = c = 1/2`, the exact uniform loss ratio is one, but the ratio is
strictly below one at every finite nonnegative `γ`.  The explicit choice
`γ = 1 / ε` shows that no smaller constant can work.  The same calculation
applies to the stock losses in the slice `γh = ζ = η = 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitBoundaryLossRatioSharpness

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- On the boundary `S = c = 1/2`, the quadratic loss ratio has a single
rational denominator after cancelling the common factor `1/2`. -/
theorem quadraticLossRatio_half_half (γ : ℝ) :
    quadraticLossRatio (1 / 2) (1 / 2) γ =
      (γ + γ ^ 2) / (1 + γ + γ ^ 2) := by
  have hD : 0 < 1 + γ + γ ^ 2 := by nlinarith [sq_nonneg (γ + 1 / 2)]
  unfold quadraticLossRatio
  field_simp [ne_of_gt hD]
  ring

/-- The exact defect from the limiting ratio one. -/
theorem one_sub_quadraticLossRatio_half_half {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - quadraticLossRatio (1 / 2) (1 / 2) γ =
      1 / (1 + γ + γ ^ 2) := by
  rw [quadraticLossRatio_half_half]
  have hD : 0 < 1 + γ + γ ^ 2 := by nlinarith [sq_nonneg γ]
  field_simp [ne_of_gt hD]
  ring

/-- The boundary ratio is strictly below its limiting value at every finite
nonnegative `γ`. -/
theorem quadraticLossRatio_half_half_lt_one {γ : ℝ} (hγ : 0 ≤ γ) :
    quadraticLossRatio (1 / 2) (1 / 2) γ < 1 := by
  rw [quadraticLossRatio_half_half, div_lt_one (by nlinarith [sq_nonneg γ] :
    0 < 1 + γ + γ ^ 2)]
  linarith

/-- At `γ = 1 / ε`, the boundary ratio is within `ε` of one.  This is an
explicit tightness witness, not merely an appeal to a limit theorem. -/
theorem exists_quadraticLossRatio_half_half_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 ≤ γ ∧ 1 - ε < quadraticLossRatio (1 / 2) (1 / 2) γ := by
  let γ := 1 / ε
  have hγ : 0 < γ := one_div_pos.mpr hε
  have hdefect : 1 / (1 + γ + γ ^ 2) < ε := by
    calc
      1 / (1 + γ + γ ^ 2) < 1 / γ :=
        one_div_lt_one_div_of_lt hγ (by nlinarith [sq_nonneg γ])
      _ = ε := by simp [γ]
  refine ⟨γ, hγ.le, ?_⟩
  have h := one_sub_quadraticLossRatio_half_half (γ := γ) hγ.le
  dsimp [γ] at h ⊢
  linarith

/-- The limiting ratio in the boundary regime is exactly one. -/
theorem limitLossRatio_one_half : limitLossRatio (1 / 2) = 1 := by
  norm_num [limitLossRatio]

/-- The combined exact uniform ratio at `S = c = 1/2` is one. -/
theorem uniformLossRatio_half_half : uniformLossRatio (1 / 2) (1 / 2) = 1 := by
  rw [uniformLossRatio_eq_limitLossRatio_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2),
    limitLossRatio_one_half]

/-- The exact remainder in the quadratic loss-gap bound is the constant
`1/2`; in particular, equality never occurs at finite `γ`. -/
theorem one_mul_hold_sub_gap_half_half (γ : ℝ) :
    (1 : ℝ) * ((1 / 2) * (1 + γ) + (1 / 2) * γ ^ 2) -
        (γ * (1 - 1 / 2) + γ ^ 2 * (1 - 1 / 2)) = 1 / 2 := by
  ring

/-- The unit constant strictly bounds the boundary loss gap for every
nonnegative `γ`. -/
theorem loss_gap_lt_one_half_half {γ : ℝ} (_hγ : 0 ≤ γ) :
    γ * (1 - 1 / 2) + γ ^ 2 * (1 - 1 / 2) <
      (1 : ℝ) * ((1 / 2) * (1 + γ) + (1 / 2) * γ ^ 2) := by
  have h := one_mul_hold_sub_gap_half_half γ
  linarith

/-- No constant below one bounds the boundary loss gap uniformly. -/
theorem one_le_of_forall_loss_gap_bound_half_half {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 1 / 2) + γ ^ 2 * (1 - 1 / 2) ≤
        R * ((1 / 2) * (1 + γ) + (1 / 2) * γ ^ 2)) :
    1 ≤ R := by
  have h' := limitLossRatio_le_of_forall
    (S := (1 / 2 : ℝ)) (c := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [limitLossRatio_one_half] at h'

/-- The first stock-loss constant is `1/2` when `γh = ζ = η = 1`. -/
theorem stockLossS_one_one_one : stockLossS 1 1 1 = 1 / 2 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The second stock-loss constant is also `1/2` when `ζ = η = 1`. -/
theorem stockLossC_one_one_boundary : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- The actual stock loss ratio in the slice `γh = ζ = η = 1` is the boundary
quadratic ratio. -/
theorem stockOwnLossRatio_one_one_one (γr : ℝ) :
    stockOwnLossRatio 1 1 γr 1 = quadraticLossRatio (1 / 2) (1 / 2) γr := by
  rw [stockOwnLossRatio_eq_quadraticLossRatio, stockLossS_one_one_one,
    stockLossC_one_one_boundary]

/-- Explicit closed form for the actual stock loss ratio in the unit slice. -/
theorem stockOwnLossRatio_one_one_one_closed (γr : ℝ) :
    stockOwnLossRatio 1 1 γr 1 = (γr + γr ^ 2) / (1 + γr + γr ^ 2) := by
  rw [stockOwnLossRatio_one_one_one, quadraticLossRatio_half_half]

/-- The actual unit-slice stock ratio is strictly below one at every finite
nonnegative discount. -/
theorem stockOwnLossRatio_one_one_one_lt_one {γr : ℝ} (hγr : 0 ≤ γr) :
    stockOwnLossRatio 1 1 γr 1 < 1 := by
  rw [stockOwnLossRatio_one_one_one]
  exact quadraticLossRatio_half_half_lt_one hγr

/-- The actual unit-slice stock ratio has the same explicit `1 / ε`
tightness witness as the quadratic boundary ratio. -/
theorem exists_stockOwnLossRatio_one_one_one_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ γr : ℝ, 0 ≤ γr ∧ 1 - ε < stockOwnLossRatio 1 1 γr 1 := by
  obtain ⟨γr, hγr, h⟩ := exists_quadraticLossRatio_half_half_gt hε
  exact ⟨γr, hγr, by rwa [stockOwnLossRatio_one_one_one]⟩

/-- One is the least uniform constant for the actual stock loss gap in the
unit slice. -/
theorem one_le_of_forall_stockLoss_bound_one_one_one {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss 1 1 γr 1 - stockHoldLoss 1 1 γr 1 ≤
        R * stockHoldLoss 1 1 γr 1) :
    1 ≤ R := by
  have h' := uniformLossRatio_stock_le_of_forall
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (R := R)
    (by norm_num) (by norm_num) h
  rw [stockLossS_one_one_one, stockLossC_one_one_boundary,
    uniformLossRatio_half_half] at h'
  exact h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitBoundaryLossRatioSharpness

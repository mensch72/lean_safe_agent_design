import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# An explicit asymptotic sharpness witness in the strict `c < S` regime

At `S = 3/4` and `c = 1/2`, the exact uniform loss ratio is the limiting
value one.  The ratio is strictly below one at every finite nonnegative
`γ`, and the explicit choice `γ = 1 / ε` comes within `ε` of one.  The same
calculation applies to the actual stock losses in the slice
`γh = 1/3`, `ζ = η = 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessOneThird

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak
open Set

/-- The first loss constant in the slice `γh = 1/3`, `ζ = η = 1`. -/
theorem stockLossS_one_third_one_one : stockLossS (1 / 3) 1 1 = 3 / 4 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The second loss constant in this slice. -/
theorem stockLossC_one_one_one_third : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- A single rational denominator for the quadratic loss ratio. -/
theorem quadraticLossRatio_three_quarters_one_half (γ : ℝ) :
    quadraticLossRatio (3 / 4) (1 / 2) γ =
      (γ + 2 * γ ^ 2) / (3 + 3 * γ + 2 * γ ^ 2) := by
  have hD : 0 < 3 + 3 * γ + 2 * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 3 / 4)]
  have hD₀ : 0 < (3 / 4 : ℝ) * (1 + γ) + (1 / 2) * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 3 / 4)]
  unfold quadraticLossRatio
  rw [div_eq_div_iff (ne_of_gt hD₀) (ne_of_gt hD)]
  ring

/-- The exact defect from the limiting ratio one. -/
theorem one_sub_quadraticLossRatio_three_quarters_one_half (γ : ℝ) :
    1 - quadraticLossRatio (3 / 4) (1 / 2) γ =
      (3 + 2 * γ) / (3 + 3 * γ + 2 * γ ^ 2) := by
  rw [quadraticLossRatio_three_quarters_one_half]
  have hD : 0 < 3 + 3 * γ + 2 * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 3 / 4)]
  apply (eq_div_iff (ne_of_gt hD)).2
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hD)]
  ring

/-- The ratio is strictly below its limiting value at every finite
nonnegative `γ`. -/
theorem quadraticLossRatio_three_quarters_one_half_lt_one {γ : ℝ} (hγ : 0 ≤ γ) :
    quadraticLossRatio (3 / 4) (1 / 2) γ < 1 := by
  rw [quadraticLossRatio_three_quarters_one_half,
    div_lt_one (by nlinarith [sq_nonneg (γ + 3 / 4)] :
      0 < 3 + 3 * γ + 2 * γ ^ 2)]
  linarith

/-- At `γ = 1 / ε`, the ratio is within `ε` of one.  This is an explicit
tightness witness, not merely an appeal to a limit theorem. -/
theorem exists_quadraticLossRatio_three_quarters_one_half_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      1 - ε < quadraticLossRatio (3 / 4) (1 / 2) γ := by
  let γ := 1 / ε
  have hγ : 0 < γ := one_div_pos.mpr hε
  have hD : 0 < 3 + 3 * γ + 2 * γ ^ 2 := by
    nlinarith [sq_nonneg γ]
  have hdefect : (3 + 2 * γ) / (3 + 3 * γ + 2 * γ ^ 2) < 1 / γ := by
    rw [div_lt_div_iff₀ hD hγ]
    nlinarith
  have hinv : 1 / γ = ε := by simp [γ]
  rw [hinv] at hdefect
  refine ⟨γ, hγ.le, ?_⟩
  have h := one_sub_quadraticLossRatio_three_quarters_one_half γ
  linarith

/-- The limiting ratio in this regime is exactly one. -/
theorem limitLossRatio_one_half_one_third : limitLossRatio (1 / 2) = 1 := by
  norm_num [limitLossRatio]

/-- The combined exact uniform ratio at `S = 3/4`, `c = 1/2` is one. -/
theorem uniformLossRatio_three_quarters_one_half :
    uniformLossRatio (3 / 4) (1 / 2) = 1 := by
  rw [uniformLossRatio_eq_limitLossRatio_of_ge
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
    limitLossRatio_one_half_one_third]

/-- The unit constant strictly bounds the quadratic loss gap for every
nonnegative `γ`. -/
theorem loss_gap_lt_one_three_quarters_one_half {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (1 - 3 / 4) + γ ^ 2 * (1 - 1 / 2) <
      (1 : ℝ) * ((3 / 4) * (1 + γ) + (1 / 2) * γ ^ 2) := by
  nlinarith

/-- No constant below one bounds this quadratic loss gap uniformly. -/
theorem one_le_of_forall_loss_gap_bound_three_quarters_one_half {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 3 / 4) + γ ^ 2 * (1 - 1 / 2) ≤
        R * ((3 / 4) * (1 + γ) + (1 / 2) * γ ^ 2)) :
    1 ≤ R := by
  have h' := uniformLossRatio_le_of_forall
    (S := (3 / 4 : ℝ)) (c := (1 / 2 : ℝ)) (R := R)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [uniformLossRatio_three_quarters_one_half] at h'

/-- The actual stock loss ratio in the `γh = 1/3`, `ζ = η = 1` slice is
the quadratic ratio with `S = 3/4` and `c = 1/2`. -/
theorem stockOwnLossRatio_one_third_one_one (γr : ℝ) :
    stockOwnLossRatio (1 / 3) 1 γr 1 =
      quadraticLossRatio (3 / 4) (1 / 2) γr := by
  rw [stockOwnLossRatio_eq_quadraticLossRatio, stockLossS_one_third_one_one,
    stockLossC_one_one_one_third]

/-- Explicit closed form for the actual stock loss ratio in this slice. -/
theorem stockOwnLossRatio_one_third_one_one_closed (γr : ℝ) :
    stockOwnLossRatio (1 / 3) 1 γr 1 =
      (γr + 2 * γr ^ 2) / (3 + 3 * γr + 2 * γr ^ 2) := by
  rw [stockOwnLossRatio_one_third_one_one,
    quadraticLossRatio_three_quarters_one_half]

/-- The actual stock ratio is strictly below one at every finite
nonnegative discount. -/
theorem stockOwnLossRatio_one_third_one_one_lt_one {γr : ℝ} (hγr : 0 ≤ γr) :
    stockOwnLossRatio (1 / 3) 1 γr 1 < 1 := by
  rw [stockOwnLossRatio_one_third_one_one]
  exact quadraticLossRatio_three_quarters_one_half_lt_one hγr

/-- The actual stock ratio has the same explicit `1 / ε` tightness
witness as the quadratic ratio. -/
theorem exists_stockOwnLossRatio_one_third_one_one_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ γr : ℝ, 0 ≤ γr ∧ 1 - ε < stockOwnLossRatio (1 / 3) 1 γr 1 := by
  obtain ⟨γr, hγr, h⟩ := exists_quadraticLossRatio_three_quarters_one_half_gt hε
  exact ⟨γr, hγr, by rwa [stockOwnLossRatio_one_third_one_one]⟩

/-- The actual stock loss gap is strictly below the unit-bound gap at
every finite nonnegative discount. -/
theorem stockUseLoss_sub_stockHoldLoss_lt_one_third_one_one {γr : ℝ} (hγr : 0 ≤ γr) :
    stockUseLoss (1 / 3) 1 γr 1 - stockHoldLoss (1 / 3) 1 γr 1 <
      stockHoldLoss (1 / 3) 1 γr 1 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_one_third_one_one, stockLossC_one_one_one_third]
  nlinarith

/-- One is the least uniform constant for the actual stock loss gap in
the `γh = 1/3`, `ζ = η = 1` slice. -/
theorem one_le_of_forall_stockLoss_bound_one_third_one_one {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss (1 / 3) 1 γr 1 - stockHoldLoss (1 / 3) 1 γr 1 ≤
        R * stockHoldLoss (1 / 3) 1 γr 1) :
    1 ≤ R := by
  have h' := uniformLossRatio_stock_le_of_forall
    (γh := (1 / 3 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (R := R)
    (by norm_num) (by norm_num) h
  rw [stockLossS_one_third_one_one, stockLossC_one_one_one_third,
    uniformLossRatio_three_quarters_one_half] at h'
  exact h'

/-- The exact uniform small-strength criterion in this slice is precisely
`β ≤ 4 log 2`. -/
theorem smallBeta_uniform_criterion_iff_one_third {β : ℝ} :
    β * uniformLossRatio (stockLossS (1 / 3) 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 ↔ β ≤ 4 * Real.log 2 := by
  rw [stockLossS_one_third_one_one, stockLossC_one_one_one_third,
    uniformLossRatio_three_quarters_one_half]
  simp

/-- At the endpoint `β = 4 log 2`, every nonnegative discount fibre in
this slice still has a unique own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_one_third_four_log_two (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint (1 / 3) 1 (γr : ℝ) 1 (4 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact smallBeta_uniform_criterion_iff_one_third.mpr le_rfl

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessOneThird

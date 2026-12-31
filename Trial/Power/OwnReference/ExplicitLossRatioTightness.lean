import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# Explicit tightness witnesses in the limiting loss-ratio regime

For `0 < c ≤ S < 1`, the exact uniform loss ratio is its limit at infinity.
This file gives an explicit discount, depending only on `S`, `c` and `ε`,
at which the quadratic loss ratio comes within `ε` of that limit.  The proof
uses an exact defect formula and an elementary `scale / γ` estimate.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioTightness

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The scale in the explicit large-discount defect estimate. -/
noncomputable def lossRatioTightnessScale (S c : ℝ) : ℝ :=
  ((1 - c) * S + (S - c)) / c ^ 2

/-- An explicit discount at which the limiting loss ratio is approached to
within `ε`. -/
noncomputable def lossRatioTightnessGamma (S c ε : ℝ) : ℝ :=
  1 + (lossRatioTightnessScale S c + 1) / ε

/-- The tightness scale is positive in the limiting regime. -/
theorem lossRatioTightnessScale_pos {S c : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) :
    0 < lossRatioTightnessScale S c := by
  have hA : 0 < (1 - c) * S := mul_pos (sub_pos.mpr hc1) hS
  have hB : 0 ≤ S - c := sub_nonneg.mpr hcS
  unfold lossRatioTightnessScale
  exact div_pos (add_pos_of_pos_of_nonneg hA hB) (pow_pos hc 2)

/-- The explicit tightness discount is at least one. -/
theorem one_le_lossRatioTightnessGamma {S c ε : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) (hε : 0 < ε) :
    1 ≤ lossRatioTightnessGamma S c ε := by
  have hscale := lossRatioTightnessScale_pos hS hc hc1 hcS
  unfold lossRatioTightnessGamma
  have hnonneg : 0 ≤ (lossRatioTightnessScale S c + 1) / ε := by positivity
  linarith

/-- The exact defect from the limiting ratio, with a single rational
denominator. -/
theorem limitLossRatio_sub_quadraticLossRatio_eq (S c γ : ℝ)
    (hc : c ≠ 0) (hD : S * (1 + γ) + c * γ ^ 2 ≠ 0) :
    limitLossRatio c - quadraticLossRatio S c γ =
      ((1 - c) * S + (S - c) * γ) / (c * (S * (1 + γ) + c * γ ^ 2)) := by
  unfold limitLossRatio quadraticLossRatio
  field_simp [hc, hD]
  ring

/-- For discounts at least one, the defect from the limiting ratio is at most
the explicit tightness scale divided by the discount. -/
theorem limitLossRatio_sub_quadraticLossRatio_le_scale_div {S c γ : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) (hγ : 1 ≤ γ) :
    limitLossRatio c - quadraticLossRatio S c γ ≤
      lossRatioTightnessScale S c / γ := by
  have hA : 0 < (1 - c) * S := mul_pos (sub_pos.mpr hc1) hS
  have hB : 0 ≤ S - c := sub_nonneg.mpr hcS
  have hAB : 0 < (1 - c) * S + (S - c) := add_pos_of_pos_of_nonneg hA hB
  have hγ0 : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hD : 0 < S * (1 + γ) + c * γ ^ 2 := by
    have h₁ : 0 < S * (1 + γ) := mul_pos hS (by linarith)
    have h₂ : 0 ≤ c * γ ^ 2 := mul_nonneg hc.le (sq_nonneg γ)
    linarith
  have hDgt : c * γ ^ 2 < S * (1 + γ) + c * γ ^ 2 := by
    have h : 0 < S * (1 + γ) := mul_pos hS (by linarith)
    linarith
  have hnum : (1 - c) * S + (S - c) * γ ≤
      ((1 - c) * S + (S - c)) * γ := by
    have h := mul_nonneg hA.le (sub_nonneg.mpr hγ)
    nlinarith
  rw [limitLossRatio_sub_quadraticLossRatio_eq S c γ hc.ne' hD.ne']
  unfold lossRatioTightnessScale
  rw [div_div]
  rw [div_le_div_iff₀ (mul_pos hc hD) (mul_pos (pow_pos hc 2) hγ0)]
  have hleft := mul_le_mul_of_nonneg_right hnum
    (mul_pos (pow_pos hc 2) hγ0).le
  have hright := mul_le_mul_of_nonneg_left hDgt.le (mul_pos hAB hc).le
  calc
    ((1 - c) * S + (S - c) * γ) * (c ^ 2 * γ) ≤
        (((1 - c) * S + (S - c)) * γ) * (c ^ 2 * γ) := hleft
    _ = ((1 - c) * S + (S - c)) * c * (c * γ ^ 2) := by ring
    _ ≤ ((1 - c) * S + (S - c)) * c * (S * (1 + γ) + c * γ ^ 2) := hright
    _ = ((1 - c) * S + (S - c)) * (c * (S * (1 + γ) + c * γ ^ 2)) := by ring

/-- The explicit discount `lossRatioTightnessGamma S c ε` comes within `ε`
of the sharp limiting loss ratio. -/
theorem limitLossRatio_sub_eps_lt_quadraticLossRatio_tightnessGamma {S c ε : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc1 : c < 1) (hcS : c ≤ S) (hε : 0 < ε) :
    limitLossRatio c - ε <
      quadraticLossRatio S c (lossRatioTightnessGamma S c ε) := by
  have hscale : 0 < lossRatioTightnessScale S c :=
    lossRatioTightnessScale_pos hS hc hc1 hcS
  have hγ : 1 ≤ lossRatioTightnessGamma S c ε :=
    one_le_lossRatioTightnessGamma hS hc hc1 hcS hε
  have hγ0 : 0 < lossRatioTightnessGamma S c ε := lt_of_lt_of_le zero_lt_one hγ
  have hmul : ε * lossRatioTightnessGamma S c ε =
      ε + (lossRatioTightnessScale S c + 1) := by
    unfold lossRatioTightnessGamma
    field_simp [hε.ne']
  have hscale_lt : lossRatioTightnessScale S c < ε * lossRatioTightnessGamma S c ε := by
    rw [hmul]
    linarith
  have hquot : lossRatioTightnessScale S c / lossRatioTightnessGamma S c ε < ε :=
    (div_lt_iff₀ hγ0).2 hscale_lt
  have hdefect := limitLossRatio_sub_quadraticLossRatio_le_scale_div
    hS hc hc1 hcS hγ
  linarith

/-- In the unit slice `γh = 1/2`, the first loss constant is `2/3`. -/
theorem stockLossS_one_half_one_one : stockLossS (1 / 2) 1 1 = 2 / 3 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The second loss constant in the unit slice is `1/2`. -/
theorem stockLossC_one_one_one_half : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- A single rational denominator for the quadratic ratio at `S = 2/3`,
`c = 1/2`. -/
theorem quadraticLossRatio_two_thirds_one_half (γ : ℝ) :
    quadraticLossRatio (2 / 3) (1 / 2) γ =
      (2 * γ + 3 * γ ^ 2) / (4 + 4 * γ + 3 * γ ^ 2) := by
  have hD : 0 < 4 + 4 * γ + 3 * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 2 / 3)]
  have hD₀ : 0 < (2 / 3 : ℝ) * (1 + γ) + (1 / 2 : ℝ) * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 2 / 3)]
  unfold quadraticLossRatio
  rw [div_eq_div_iff (ne_of_gt hD₀) (ne_of_gt hD)]
  ring

/-- The exact defect from the limiting ratio one in this instance. -/
theorem one_sub_quadraticLossRatio_two_thirds_one_half (γ : ℝ) :
    1 - quadraticLossRatio (2 / 3) (1 / 2) γ =
      (4 + 2 * γ) / (4 + 4 * γ + 3 * γ ^ 2) := by
  rw [quadraticLossRatio_two_thirds_one_half]
  have hD : 0 < 4 + 4 * γ + 3 * γ ^ 2 := by
    nlinarith [sq_nonneg (γ + 2 / 3)]
  apply (eq_div_iff (ne_of_gt hD)).2
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hD)]
  ring

/-- The ratio is strictly below its limiting value at every finite
nonnegative discount. -/
theorem quadraticLossRatio_two_thirds_one_half_lt_one {γ : ℝ} (hγ : 0 ≤ γ) :
    quadraticLossRatio (2 / 3) (1 / 2) γ < 1 := by
  rw [quadraticLossRatio_two_thirds_one_half,
    div_lt_one (by nlinarith [sq_nonneg (γ + 2 / 3)] :
      0 < 4 + 4 * γ + 3 * γ ^ 2)]
  linarith

/-- The limiting ratio for `c = 1/2` is one. -/
theorem limitLossRatio_one_half_unit : limitLossRatio (1 / 2) = 1 := by
  norm_num [limitLossRatio]

/-- The exact uniform ratio at `S = 2/3`, `c = 1/2` is one. -/
theorem uniformLossRatio_two_thirds_one_half :
    uniformLossRatio (2 / 3) (1 / 2) = 1 := by
  rw [uniformLossRatio_eq_limitLossRatio_of_ge
    (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3), limitLossRatio_one_half_unit]

/-- The general tightness scale evaluates to two in this instance. -/
theorem lossRatioTightnessScale_two_thirds_one_half :
    lossRatioTightnessScale (2 / 3) (1 / 2) = 2 := by
  norm_num [lossRatioTightnessScale]

/-- The general explicit discount specialises to `1 + 3 / ε`. -/
theorem lossRatioTightnessGamma_two_thirds_one_half (ε : ℝ) :
    lossRatioTightnessGamma (2 / 3) (1 / 2) ε = 1 + 3 / ε := by
  norm_num [lossRatioTightnessGamma, lossRatioTightnessScale]

/-- The general tightness theorem at `S = 2/3`, `c = 1/2`. -/
theorem quadraticLossRatio_two_thirds_one_half_tightness {ε : ℝ} (hε : 0 < ε) :
    1 - ε < quadraticLossRatio (2 / 3) (1 / 2)
      (lossRatioTightnessGamma (2 / 3) (1 / 2) ε) := by
  have h := limitLossRatio_sub_eps_lt_quadraticLossRatio_tightnessGamma
    (S := (2 / 3 : ℝ)) (c := (1 / 2 : ℝ)) (ε := ε)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε
  rwa [limitLossRatio_one_half_unit] at h

/-- The completely explicit discount `1 + 3 / ε` comes within `ε` of one. -/
theorem quadraticLossRatio_two_thirds_one_half_explicit_tightness {ε : ℝ}
    (hε : 0 < ε) :
    1 - ε < quadraticLossRatio (2 / 3) (1 / 2) (1 + 3 / ε) := by
  rw [← lossRatioTightnessGamma_two_thirds_one_half ε]
  exact quadraticLossRatio_two_thirds_one_half_tightness hε

/-- The explicit discount is at least one, hence physically nonnegative. -/
theorem one_le_one_add_three_div {ε : ℝ} (hε : 0 < ε) : 1 ≤ 1 + 3 / ε := by
  have hnonneg : 0 ≤ 3 / ε := by positivity
  linarith

/-- The actual stock loss ratio in the `γh = 1/2`, `ζ = η = 1` slice is
the quadratic ratio with `S = 2/3` and `c = 1/2`. -/
theorem stockOwnLossRatio_one_half_one_one (γr : ℝ) :
    stockOwnLossRatio (1 / 2) 1 γr 1 =
      quadraticLossRatio (2 / 3) (1 / 2) γr := by
  rw [stockOwnLossRatio_eq_quadraticLossRatio, stockLossS_one_half_one_one,
    stockLossC_one_one_one_half]

/-- Explicit closed form for the actual stock loss ratio in this slice. -/
theorem stockOwnLossRatio_one_half_one_one_closed (γr : ℝ) :
    stockOwnLossRatio (1 / 2) 1 γr 1 =
      (2 * γr + 3 * γr ^ 2) / (4 + 4 * γr + 3 * γr ^ 2) := by
  rw [stockOwnLossRatio_one_half_one_one, quadraticLossRatio_two_thirds_one_half]

/-- The actual stock ratio is strictly below one at every finite
nonnegative discount. -/
theorem stockOwnLossRatio_one_half_one_one_lt_one {γr : ℝ} (hγr : 0 ≤ γr) :
    stockOwnLossRatio (1 / 2) 1 γr 1 < 1 := by
  rw [stockOwnLossRatio_one_half_one_one]
  exact quadraticLossRatio_two_thirds_one_half_lt_one hγr

/-- The actual stock ratio has the explicit `1 + 3 / ε` tightness witness. -/
theorem stockOwnLossRatio_one_half_one_one_explicit_tightness {ε : ℝ}
    (hε : 0 < ε) :
    1 - ε < stockOwnLossRatio (1 / 2) 1 (1 + 3 / ε) 1 := by
  rw [stockOwnLossRatio_one_half_one_one]
  exact quadraticLossRatio_two_thirds_one_half_explicit_tightness hε

/-- The actual stock loss gap is strictly below the unit-bound gap at every
finite nonnegative discount. -/
theorem stockUseLoss_sub_stockHoldLoss_lt_one_half_one_one {γr : ℝ}
    (hγr : 0 ≤ γr) :
    stockUseLoss (1 / 2) 1 γr 1 - stockHoldLoss (1 / 2) 1 γr 1 <
      stockHoldLoss (1 / 2) 1 γr 1 := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula,
    stockLossS_one_half_one_one, stockLossC_one_one_one_half]
  nlinarith

/-- One is the least uniform constant for the actual stock loss gap in the
`γh = 1/2`, `ζ = η = 1` slice. -/
theorem one_le_of_forall_stockLoss_bound_one_half_one_one {R : ℝ}
    (h : ∀ γr : ℝ, 0 ≤ γr →
      stockUseLoss (1 / 2) 1 γr 1 - stockHoldLoss (1 / 2) 1 γr 1 ≤
        R * stockHoldLoss (1 / 2) 1 γr 1) :
    1 ≤ R := by
  have h' := uniformLossRatio_stock_le_of_forall
    (γh := (1 / 2 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (R := R)
    (by norm_num) (by norm_num) h
  rw [stockLossS_one_half_one_one, stockLossC_one_one_one_half,
    uniformLossRatio_two_thirds_one_half] at h'
  exact h'

/-- The exact uniform small-strength criterion in this slice is precisely
`β ≤ 4 log 2`. -/
theorem smallBeta_uniform_criterion_iff_one_half {β : ℝ} :
    β * uniformLossRatio (stockLossS (1 / 2) 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 ↔ β ≤ 4 * Real.log 2 := by
  rw [stockLossS_one_half_one_one, stockLossC_one_one_one_half,
    uniformLossRatio_two_thirds_one_half]
  simp

/-- At the endpoint `β = 4 log 2`, every nonnegative discount fibre in this
slice still has a unique own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_one_half_four_log_two
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint (1 / 2) 1 (γr : ℝ) 1 (4 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_uniform
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact smallBeta_uniform_criterion_iff_one_half.mpr le_rfl

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioTightness

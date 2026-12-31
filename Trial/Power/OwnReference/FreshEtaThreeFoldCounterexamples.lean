import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Fresh rational fold-threshold counterexamples at `η = 3`

On the slice `(γh, ζ, η) = (3, 1, 3)`, the pure-loss ratio is
`(8 * γr ^ 2 + γr + 1) / (64 * γr ^ 2 + 64 * γr + 1)`.
It takes the same value `1 / 11` at the distinct positive discounts `5 / 24`
and `2`, while its value at the intermediate discount `1 / 2` is `1 / 14`.
These explicit values refute unconditional injectivity and monotonicity laws
for both fold thresholds.  We also give exact radical threshold values at
`γr = 1 / 2`, rational discriminant witnesses on both sides of `log 2`, and
the corrected conditional discriminant characterisations.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EtaThreeConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(3, 1, η = 3)` -/

lemma stockLossC_one_eta_three : stockLossC 1 3 = 1 / 8 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_three_one_eta_three : stockLossS 3 1 3 = 1 / 64 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The hypothesis `stockLossC ≤ stockLossS` of the older conditional
comparison law fails throughout this fresh slice. -/
theorem not_stockLossC_le_stockLossS_three_one_eta_three :
    ¬ stockLossC 1 3 ≤ stockLossS 3 1 3 := by
  rw [stockLossC_one_eta_three, stockLossS_three_one_eta_three]
  norm_num

theorem stockHoldLoss_three_one_eta_three (r : ℝ) :
    stockHoldLoss 3 1 r 3 = (8 * r ^ 2 + r + 1) / 64 := by
  rw [stockHoldLoss_eq_formula, stockLossS_three_one_eta_three,
    stockLossC_one_eta_three]
  ring

theorem stockUseLoss_three_one_eta_three (r : ℝ) :
    stockUseLoss 3 1 r 3 = (64 * r ^ 2 + 64 * r + 1) / 64 := by
  rw [stockUseLoss_eq_formula, stockLossS_three_one_eta_three]
  ring

theorem stockOwnLossRatio_three_one_eta_three (r : ℝ) :
    stockOwnLossRatio 3 1 r 3 =
      (8 * r ^ 2 + r + 1) / (64 * r ^ 2 + 64 * r + 1) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_eta_three, stockUseLoss_three_one_eta_three]
  exact div_div_div_cancel_right₀ (by norm_num : (64 : ℝ) ≠ 0) _ _

/-! ## Three explicit rational discounts -/

lemma stockHoldLoss_three_one_five_twentyfourths_eta_three :
    stockHoldLoss 3 1 (5 / 24) 3 = 7 / 288 := by
  rw [stockHoldLoss_three_one_eta_three]
  norm_num

lemma stockUseLoss_three_one_five_twentyfourths_eta_three :
    stockUseLoss 3 1 (5 / 24) 3 = 77 / 288 := by
  rw [stockUseLoss_three_one_eta_three]
  norm_num

lemma stockHoldLoss_three_one_half_eta_three :
    stockHoldLoss 3 1 (1 / 2) 3 = 7 / 128 := by
  rw [stockHoldLoss_three_one_eta_three]
  norm_num

lemma stockUseLoss_three_one_half_eta_three :
    stockUseLoss 3 1 (1 / 2) 3 = 49 / 64 := by
  rw [stockUseLoss_three_one_eta_three]
  norm_num

lemma stockHoldLoss_three_one_two_eta_three :
    stockHoldLoss 3 1 2 3 = 35 / 64 := by
  rw [stockHoldLoss_three_one_eta_three]
  norm_num

lemma stockUseLoss_three_one_two_eta_three :
    stockUseLoss 3 1 2 3 = 385 / 64 := by
  rw [stockUseLoss_three_one_eta_three]
  norm_num

lemma stockOwnLossRatio_three_one_five_twentyfourths_eta_three :
    stockOwnLossRatio 3 1 (5 / 24) 3 = 1 / 11 := by
  rw [stockOwnLossRatio_three_one_eta_three]
  norm_num

lemma stockOwnLossRatio_three_one_half_eta_three :
    stockOwnLossRatio 3 1 (1 / 2) 3 = 1 / 14 := by
  rw [stockOwnLossRatio_three_one_eta_three]
  norm_num

lemma stockOwnLossRatio_three_one_two_eta_three :
    stockOwnLossRatio 3 1 2 3 = 1 / 11 := by
  rw [stockOwnLossRatio_three_one_eta_three]
  norm_num

/-! ## Equality and monotonicity counterexamples for both thresholds -/

theorem stockOwnFoldStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two :
    stockOwnFoldStrengthThreshold 3 1 (5 / 24) 3 =
      stockOwnFoldStrengthThreshold 3 1 2 3 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_five_twentyfourths_eta_three,
    stockOwnLossRatio_three_one_two_eta_three]

theorem stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two :
    stockOwnFoldLowerStrengthThreshold 3 1 (5 / 24) 3 =
      stockOwnFoldLowerStrengthThreshold 3 1 2 3 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_five_twentyfourths_eta_three,
    stockOwnLossRatio_three_one_two_eta_three]

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_eta_three :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 3 1 r₁ 3 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 3 ↔ r₁ = r₂)) := by
  intro h
  have heq : (5 / 24 : ℝ) = 2 :=
    (h (5 / 24) 2 (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_three_one_eta_three :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 3 1 r₁ 3 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 3 ↔ r₁ = r₂)) := by
  intro h
  have heq : (5 / 24 : ℝ) = 2 :=
    (h (5 / 24) 2 (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two
  norm_num at heq

/-- The equal thresholds at `5/24 < 2` refute strict antitonicity of the
upper threshold, even on positive discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_three_one_eta_three :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₂ 3 <
        stockOwnFoldStrengthThreshold 3 1 r₁ 3) := by
  intro h
  have hlt := h (5 / 24) 2 (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two] at hlt
  exact (lt_irrefl _ hlt)

/-- The equal thresholds at `5/24 < 2` refute strict monotonicity of the
lower threshold, even on positive discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_three_one_eta_three :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₁ 3 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 3) := by
  intro h
  have hlt := h (5 / 24) 2 (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_eq_two] at hlt
  exact (lt_irrefl _ hlt)

theorem stockOwnFoldStrengthThreshold_three_one_half_eta_three_lt_five_twentyfourths :
    stockOwnFoldStrengthThreshold 3 1 (1 / 2) 3 <
      stockOwnFoldStrengthThreshold 3 1 (5 / 24) 3 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_half_eta_three,
    stockOwnLossRatio_three_one_five_twentyfourths_eta_three]
  norm_num

theorem stockOwnFoldStrengthThreshold_three_one_half_eta_three_lt_two :
    stockOwnFoldStrengthThreshold 3 1 (1 / 2) 3 <
      stockOwnFoldStrengthThreshold 3 1 2 3 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_half_eta_three,
    stockOwnLossRatio_three_one_two_eta_three]
  norm_num

/-- The upper threshold is not monotone in `γr` on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_eta_three :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 3) := by
  intro hmono
  have hle := hmono (show (5 / 24 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_half_eta_three_lt_five_twentyfourths) hle

/-- The upper threshold is not antitone in `γr` on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_eta_three :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 3) := by
  intro hanti
  have hle := hanti (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_three_one_half_eta_three_lt_two) hle

theorem stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_lt_half :
    stockOwnFoldLowerStrengthThreshold 3 1 (5 / 24) 3 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 3 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_half_eta_three,
    stockOwnLossRatio_three_one_five_twentyfourths_eta_three]
  norm_num

theorem stockOwnFoldLowerStrengthThreshold_three_one_two_eta_three_lt_half :
    stockOwnFoldLowerStrengthThreshold 3 1 2 3 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 3 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_half_eta_three,
    stockOwnLossRatio_three_one_two_eta_three]
  norm_num

/-- The lower threshold is not monotone in `γr` on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_eta_three :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 3) := by
  intro hmono
  have hle := hmono (show (1 / 2 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_two_eta_three_lt_half) hle

/-- The lower threshold is not antitone in `γr` on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_eta_three :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 3) := by
  intro hanti
  have hle := hanti (show (5 / 24 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_five_twentyfourths_eta_three_lt_half) hle

/-! ## Exact radical threshold values at `γr = 1/2` -/

lemma sqrt_one_fourteenth : Real.sqrt (1 / 14 : ℝ) = Real.sqrt 14 / 14 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
  norm_num

theorem stockOwnFoldStrengthThreshold_three_one_half_eta_three_value :
    stockOwnFoldStrengthThreshold 3 1 (1 / 2) 3 =
      Real.log 2 * (15 + 2 * Real.sqrt 14) / 13 := by
  have hH : 0 ≤ stockHoldLoss 3 1 (1 / 2) 3 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 (1 / 2) 3 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_half_eta_three]
  have hs : Real.sqrt 14 < 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : (1 : ℝ) - Real.sqrt 14 / 14 ≠ 0 := by
    have hlt : Real.sqrt 14 / 14 < 1 := (div_lt_one (by norm_num)).2 hs
    linarith
  have h14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hfac : (1 + Real.sqrt (1 / 14 : ℝ)) / (1 - Real.sqrt (1 / 14)) =
      (15 + 2 * Real.sqrt 14) / 13 := by
    rw [sqrt_one_fourteenth]
    field_simp [hden]
    nlinarith [h14]
  calc
    Real.log 2 * (1 + Real.sqrt (1 / 14)) / (1 - Real.sqrt (1 / 14)) =
        Real.log 2 * ((1 + Real.sqrt (1 / 14)) / (1 - Real.sqrt (1 / 14))) := by ring
    _ = Real.log 2 * ((15 + 2 * Real.sqrt 14) / 13) := by rw [hfac]
    _ = Real.log 2 * (15 + 2 * Real.sqrt 14) / 13 := by ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_half_eta_three_value :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 3 =
      Real.log 2 * (15 - 2 * Real.sqrt 14) / 13 := by
  have hH : 0 ≤ stockHoldLoss 3 1 (1 / 2) 3 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 (1 / 2) 3 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_half_eta_three]
  have hden : (1 : ℝ) + Real.sqrt 14 / 14 ≠ 0 := by positivity
  have h14 : (Real.sqrt 14) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hfac : (1 - Real.sqrt (1 / 14 : ℝ)) / (1 + Real.sqrt (1 / 14)) =
      (15 - 2 * Real.sqrt 14) / 13 := by
    rw [sqrt_one_fourteenth]
    field_simp [hden]
    nlinarith [h14]
  calc
    Real.log 2 * (1 - Real.sqrt (1 / 14)) / (1 + Real.sqrt (1 / 14)) =
        Real.log 2 * ((1 - Real.sqrt (1 / 14)) / (1 + Real.sqrt (1 / 14))) := by ring
    _ = Real.log 2 * ((15 - 2 * Real.sqrt 14) / 13) := by rw [hfac]
    _ = Real.log 2 * (15 - 2 * Real.sqrt 14) / 13 := by ring

/-! ## Discriminant witnesses and the corrected conditional laws -/

/-- At `γr = 1/2`, the lower threshold is strictly above `1/10`. -/
theorem one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_half_eta_three :
    (1 / 10 : ℝ) < stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 3 := by
  rw [stockOwnFoldLowerStrengthThreshold_three_one_half_eta_three_value]
  have hs : Real.sqrt 14 < 15 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfactor : (15 / 26 : ℝ) < (15 - 2 * Real.sqrt 14) / 13 := by
    linarith
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (1 / 10 : ℝ) < (693 / 1000) * (15 / 26) := by norm_num
    _ < Real.log 2 * (15 / 26) :=
      mul_lt_mul_of_pos_right hlog (by norm_num)
    _ < Real.log 2 * ((15 - 2 * Real.sqrt 14) / 13) :=
      mul_lt_mul_of_pos_left hfactor hlogpos
    _ = Real.log 2 * (15 - 2 * Real.sqrt 14) / 13 := by ring

/-- At `γr = 1/2`, the upper threshold is strictly above `1`. -/
theorem one_lt_stockOwnFoldStrengthThreshold_three_one_half_eta_three :
    (1 : ℝ) < stockOwnFoldStrengthThreshold 3 1 (1 / 2) 3 := by
  rw [stockOwnFoldStrengthThreshold_three_one_half_eta_three_value]
  have hs : (7 / 2 : ℝ) < Real.sqrt 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfactor : (22 / 13 : ℝ) < (15 + 2 * Real.sqrt 14) / 13 := by
    linarith
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (1 : ℝ) < (693 / 1000) * (22 / 13) := by norm_num
    _ < Real.log 2 * (22 / 13) :=
      mul_lt_mul_of_pos_right hlog (by norm_num)
    _ < Real.log 2 * ((15 + 2 * Real.sqrt 14) / 13) :=
      mul_lt_mul_of_pos_left hfactor hlogpos
    _ = Real.log 2 * (15 + 2 * Real.sqrt 14) / 13 := by ring

/-- Positive discriminant below `log 2`: the rational strength `1/10` lies
below the lower threshold. -/
theorem stockOwnFoldDiscriminant_pos_three_one_half_eta_three_one_tenth :
    0 < stockOwnFoldDiscriminant 3 1 (1 / 2) 3 (1 / 10) := by
  apply (stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) (1 / 10)).2
  exact Or.inl one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_half_eta_three

/-- Negative discriminant above `log 2`: the rational strength `1` lies
strictly between the two thresholds. -/
theorem stockOwnFoldDiscriminant_neg_three_one_half_eta_three_one :
    stockOwnFoldDiscriminant 3 1 (1 / 2) 3 1 < 0 := by
  apply (stockOwnFoldDiscriminant_neg_iff
    (by norm_num) (by norm_num) (by norm_num) 1).2
  constructor
  · have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
      (γh := 3) (ζ := 1) (γr := (1 / 2 : ℝ)) (η := 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hlog : Real.log 2 < (1 : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith
  · exact one_lt_stockOwnFoldStrengthThreshold_three_one_half_eta_three

/-- Positive discriminant and positive strength do not unconditionally imply
`log 2 < β`. -/
theorem not_discriminant_pos_imp_log_two_lt_three_one_half_eta_three :
    ¬ (∀ β : ℝ, 0 < β → 0 < stockOwnFoldDiscriminant 3 1 (1 / 2) 3 β →
      Real.log 2 < β) := by
  intro h
  have hβ := h (1 / 10) (by norm_num)
    stockOwnFoldDiscriminant_pos_three_one_half_eta_three_one_tenth
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- `log 2 < β` does not unconditionally imply nonnegative discriminant. -/
theorem not_log_two_lt_imp_discriminant_nonneg_three_one_half_eta_three :
    ¬ (∀ β : ℝ, Real.log 2 < β →
      0 ≤ stockOwnFoldDiscriminant 3 1 (1 / 2) 3 β) := by
  intro h
  have hnn := h 1 (by linarith [Real.log_two_lt_d9])
  have hneg := stockOwnFoldDiscriminant_neg_three_one_half_eta_three_one
  linarith

/-- Corrected law above `log 2`: positive discriminant is equivalent to
being strictly above the upper threshold. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_half_eta_three
    {β : ℝ} (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 3 1 (1 / 2) 3 β ↔
      stockOwnFoldStrengthThreshold 3 1 (1 / 2) 3 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := (1 / 2 : ℝ)) (η := 3)
    (by norm_num) (by norm_num) (by norm_num)
  rw [stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) β]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt_of_ge (le_of_lt (hlow.trans hβ)))
    · exact h
  · intro h
    exact Or.inr h

/-- Corrected law below `log 2`: positive discriminant is equivalent to
being strictly below the lower threshold. -/
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_half_eta_three
    {β : ℝ} (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 3 1 (1 / 2) 3 β ↔
      β < stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 3 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := (1 / 2 : ℝ)) (η := 3)
    (by norm_num) (by norm_num) (by norm_num)
  rw [stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) β]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt_of_ge (le_of_lt (hβ.trans hup)))
  · intro h
    exact Or.inl h

end SafeAgents.StockChain.OwnFixedPoint.EtaThreeConditionalCounterexamples

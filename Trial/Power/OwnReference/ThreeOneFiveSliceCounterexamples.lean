import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Rational fold-threshold counterexamples on the slice `(3, 1, 5)`

On the fresh slice `(γh, ζ, η) = (3, 1, 5)`, the pure-loss constants are
`S = 1 / 1024` and `c = 1 / 32`.  The pure-loss ratio is

`(32 * r ^ 2 + r + 1) / (1024 * r ^ 2 + 1024 * r + 1)`.

Its fibres are described exactly by `r₁ = r₂` or
`1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33 = 0`.  The distinct positive
discounts `1 / 8` and `37 / 96` have the same ratio `13 / 1160`, while the
ratio drops to `13 / 1284` at `1 / 4` and rises to `19 / 1538` at `1 / 2`.
These values refute unconditional injectivity, strict monotonicity,
strict antitonicity, monotonicity and antitonicity of both fold thresholds.
The corrected polynomial comparison laws are proved without any hypothesis
relating the two pure-loss constants.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ThreeOneFiveSliceConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(3, 1, 5)` -/

lemma stockLossC_three_one_five_slice : stockLossC 1 5 = 1 / 32 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_three_one_five_slice : stockLossS 3 1 5 = 1 / 1024 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The hypothesis `stockLossC ≤ stockLossS` of the older conditional
comparison law fails on this slice. -/
theorem not_stockLossC_le_stockLossS_three_one_five_slice :
    ¬ stockLossC 1 5 ≤ stockLossS 3 1 5 := by
  rw [stockLossC_three_one_five_slice, stockLossS_three_one_five_slice]
  norm_num

theorem stockHoldLoss_three_one_five_slice (r : ℝ) :
    stockHoldLoss 3 1 r 5 = (32 * r ^ 2 + r + 1) / 1024 := by
  rw [stockHoldLoss_eq_formula, stockLossS_three_one_five_slice,
    stockLossC_three_one_five_slice]
  ring

theorem stockUseLoss_three_one_five_slice (r : ℝ) :
    stockUseLoss 3 1 r 5 = (1024 * r ^ 2 + 1024 * r + 1) / 1024 := by
  rw [stockUseLoss_eq_formula, stockLossS_three_one_five_slice]
  ring

theorem stockOwnLossRatio_three_one_five_slice (r : ℝ) :
    stockOwnLossRatio 3 1 r 5 =
      (32 * r ^ 2 + r + 1) / (1024 * r ^ 2 + 1024 * r + 1) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_five_slice, stockUseLoss_three_one_five_slice]
  exact div_div_div_cancel_right₀ (by norm_num : (1024 : ℝ) ≠ 0) _ _

lemma threeOneFiveSliceLossRatioDenom_pos {r : ℝ} (hr : 0 < r) :
    0 < 1024 * r ^ 2 + 1024 * r + 1 := by
  nlinarith [sq_nonneg r]

/-! ## Exact fibres of the loss ratio and of both thresholds -/

/-- Two positive real discounts on this slice have the same pure-loss ratio
exactly when they coincide or satisfy the displayed bilinear relation. -/
theorem stockOwnLossRatio_three_one_five_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 5 = stockOwnLossRatio 3 1 r₂ 5 ↔
      r₁ = r₂ ∨ 1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33 = 0 := by
  rw [stockOwnLossRatio_three_one_five_slice, stockOwnLossRatio_three_one_five_slice,
    div_eq_div_iff (ne_of_gt (threeOneFiveSliceLossRatioDenom_pos hr₁))
      (ne_of_gt (threeOneFiveSliceLossRatioDenom_pos hr₂))]
  have hfac :
      (32 * r₁ ^ 2 + r₁ + 1) * (1024 * r₂ ^ 2 + 1024 * r₂ + 1) -
        (32 * r₂ ^ 2 + r₂ + 1) * (1024 * r₁ ^ 2 + 1024 * r₁ + 1) =
        31 * (r₁ - r₂) *
          (1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33) := by ring
  constructor
  · intro h
    have hsub :
        (32 * r₁ ^ 2 + r₁ + 1) * (1024 * r₂ ^ 2 + 1024 * r₂ + 1) -
          (32 * r₂ ^ 2 + r₂ + 1) * (1024 * r₁ ^ 2 + 1024 * r₁ + 1) = 0 := by
      linarith
    rw [hfac] at hsub
    rcases mul_eq_zero.mp hsub with hdiff | hbilin
    · left
      linarith
    · exact Or.inr hbilin
  · intro h
    rw [← sub_eq_zero, hfac]
    rcases h with rfl | h
    · ring
    · rw [h]
      ring

/-- Equality of the upper fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldStrengthThreshold_three_one_five_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 5 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 5 ↔
      r₁ = r₂ ∨ 1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33 = 0 := by
  rw [stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 5)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_five_slice_eq_iff r₁ r₂ hr₁ hr₂

/-- Equality of the lower fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 5 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 5 ↔
      r₁ = r₂ ∨ 1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33 = 0 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 5)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_five_slice_eq_iff r₁ r₂ hr₁ hr₂

/-! ## Explicit rational losses, ratios and order reversals -/

lemma stockHoldLoss_three_one_five_slice_eighth :
    stockHoldLoss 3 1 (1 / 8) 5 = 13 / 8192 := by
  rw [stockHoldLoss_three_one_five_slice]
  norm_num

lemma stockUseLoss_three_one_five_slice_eighth :
    stockUseLoss 3 1 (1 / 8) 5 = 145 / 1024 := by
  rw [stockUseLoss_three_one_five_slice]
  norm_num

lemma stockHoldLoss_three_one_five_slice_thirtyseven_ninety_sixths :
    stockHoldLoss 3 1 (37 / 96) 5 = 221 / 36864 := by
  rw [stockHoldLoss_three_one_five_slice]
  norm_num

lemma stockUseLoss_three_one_five_slice_thirtyseven_ninety_sixths :
    stockUseLoss 3 1 (37 / 96) 5 = 2465 / 4608 := by
  rw [stockUseLoss_three_one_five_slice]
  norm_num

lemma stockHoldLoss_three_one_five_slice_quarter :
    stockHoldLoss 3 1 (1 / 4) 5 = 13 / 4096 := by
  rw [stockHoldLoss_three_one_five_slice]
  norm_num

lemma stockUseLoss_three_one_five_slice_quarter :
    stockUseLoss 3 1 (1 / 4) 5 = 321 / 1024 := by
  rw [stockUseLoss_three_one_five_slice]
  norm_num

lemma stockHoldLoss_three_one_five_slice_half :
    stockHoldLoss 3 1 (1 / 2) 5 = 19 / 2048 := by
  rw [stockHoldLoss_three_one_five_slice]
  norm_num

lemma stockUseLoss_three_one_five_slice_half :
    stockUseLoss 3 1 (1 / 2) 5 = 769 / 1024 := by
  rw [stockUseLoss_three_one_five_slice]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_eighth :
    stockOwnLossRatio 3 1 (1 / 8) 5 = 13 / 1160 := by
  rw [stockOwnLossRatio_three_one_five_slice]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_thirtyseven_ninety_sixths :
    stockOwnLossRatio 3 1 (37 / 96) 5 = 13 / 1160 := by
  rw [stockOwnLossRatio_three_one_five_slice]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_quarter :
    stockOwnLossRatio 3 1 (1 / 4) 5 = 13 / 1284 := by
  rw [stockOwnLossRatio_three_one_five_slice]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_half :
    stockOwnLossRatio 3 1 (1 / 2) 5 = 19 / 1538 := by
  rw [stockOwnLossRatio_three_one_five_slice]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_quarter_lt_eighth :
    stockOwnLossRatio 3 1 (1 / 4) 5 < stockOwnLossRatio 3 1 (1 / 8) 5 := by
  rw [stockOwnLossRatio_three_one_five_slice_quarter,
    stockOwnLossRatio_three_one_five_slice_eighth]
  norm_num

lemma stockOwnLossRatio_three_one_five_slice_quarter_lt_half :
    stockOwnLossRatio 3 1 (1 / 4) 5 < stockOwnLossRatio 3 1 (1 / 2) 5 := by
  rw [stockOwnLossRatio_three_one_five_slice_quarter,
    stockOwnLossRatio_three_one_five_slice_half]
  norm_num

/-! ## Equality and monotonicity counterexamples for both thresholds -/

/-- The distinct positive discounts `1 / 8` and `37 / 96` have the same upper
fold threshold. -/
theorem stockOwnFoldStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths :
    stockOwnFoldStrengthThreshold 3 1 (1 / 8) 5 =
      stockOwnFoldStrengthThreshold 3 1 (37 / 96) 5 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (37 / 96 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_five_slice_eighth,
    stockOwnLossRatio_three_one_five_slice_thirtyseven_ninety_sixths]

/-- The same distinct discounts have the same lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 8) 5 =
      stockOwnFoldLowerStrengthThreshold 3 1 (37 / 96) 5 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (37 / 96 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_five_slice_eighth,
    stockOwnLossRatio_three_one_five_slice_thirtyseven_ninety_sixths]

theorem stockOwnFoldStrengthThreshold_three_one_five_slice_quarter_lt_eighth :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 5 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 8) 5 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 4 : ℝ)) (γr₂ := (1 / 8 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_five_slice_quarter_lt_eighth

theorem stockOwnFoldStrengthThreshold_three_one_five_slice_quarter_lt_half :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 5 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 2) 5 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 4 : ℝ)) (γr₂ := (1 / 2 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_five_slice_quarter_lt_half

theorem stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_lt_quarter :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 8) 5 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 5 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (1 / 4 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_five_slice_quarter_lt_eighth

theorem stockOwnFoldLowerStrengthThreshold_three_one_five_slice_half_lt_quarter :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 5 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 5 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 2 : ℝ)) (γr₂ := (1 / 4 : ℝ)) (η := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_five_slice_quarter_lt_half

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 3 1 r₁ 5 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 5 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 8 : ℝ) = 37 / 96 :=
    (h (1 / 8) (37 / 96) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 3 1 r₁ 5 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 5 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 8 : ℝ) = 37 / 96 :=
    (h (1 / 8) (37 / 96) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths
  norm_num at heq

/-- The equal upper thresholds at `1 / 8 < 37 / 96` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₂ 5 <
        stockOwnFoldStrengthThreshold 3 1 r₁ 5) := by
  intro h
  have hlt := h (1 / 8) (37 / 96) (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths] at hlt
  exact lt_irrefl _ hlt

/-- The equal upper thresholds at `1 / 8 < 37 / 96` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictMono_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₁ 5 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 5) := by
  intro h
  have hlt := h (1 / 8) (37 / 96) (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 8 < 37 / 96` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictAnti_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₂ 5 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₁ 5) := by
  intro h
  have hlt := h (1 / 8) (37 / 96) (by norm_num) (by norm_num)
  rw [← stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 8 < 37 / 96` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_three_one_five_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₁ 5 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 5) := by
  intro h
  have hlt := h (1 / 8) (37 / 96) (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_eq_thirtyseven_ninety_sixths] at hlt
  exact lt_irrefl _ hlt

/-- The upper threshold strictly decreases from `1 / 8` to `1 / 4`, so it is
not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_five_slice :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 5) := by
  intro hmono
  have hle := hmono (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_five_slice_quarter_lt_eighth) hle

/-- The upper threshold strictly increases from `1 / 4` to `1 / 2`, so it is
not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_five_slice :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 5) := by
  intro hanti
  have hle := hanti (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_five_slice_quarter_lt_half) hle

/-- The lower threshold strictly increases from `1 / 8` to `1 / 4`, so it is
not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_five_slice :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 5) := by
  intro hanti
  have hle := hanti (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_five_slice_eighth_lt_quarter) hle

/-- The lower threshold strictly decreases from `1 / 4` to `1 / 2`, so it is
not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_five_slice :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 5) := by
  intro hmono
  have hle := hmono (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_five_slice_half_lt_quarter) hle

/-! ## Corrected polynomial comparison laws -/

/-- On positive discounts, strict comparison of the loss ratios is exactly
the displayed polynomial sign condition. -/
theorem stockOwnLossRatio_three_one_five_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 5 < stockOwnLossRatio 3 1 r₂ 5 ↔
      (r₁ - r₂) * (1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33) < 0 := by
  rw [stockOwnLossRatio_three_one_five_slice, stockOwnLossRatio_three_one_five_slice,
    div_lt_div_iff₀ (threeOneFiveSliceLossRatioDenom_pos hr₁)
      (threeOneFiveSliceLossRatioDenom_pos hr₂)]
  have hfac :
      (32 * r₁ ^ 2 + r₁ + 1) * (1024 * r₂ ^ 2 + 1024 * r₂ + 1) -
        (32 * r₂ ^ 2 + r₂ + 1) * (1024 * r₁ ^ 2 + 1024 * r₁ + 1) =
        31 * (r₁ - r₂) *
          (1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33) := by ring
  constructor <;> intro h <;> nlinarith [hfac]

/-- Corrected upper-threshold comparison law on this slice: no hypothesis
relating `stockLossC` and `stockLossS` is needed. -/
theorem stockOwnFoldStrengthThreshold_three_one_five_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 5 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 5 ↔
      (r₁ - r₂) * (1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33) < 0 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 5)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_five_slice_lt_iff r₁ r₂ hr₁ hr₂

/-- Corrected lower-threshold comparison law on this slice, with the
opposite polynomial sign from the upper threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_five_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 5 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 5 ↔
      0 < (r₁ - r₂) * (1024 * r₁ * r₂ - 32 * r₁ - 32 * r₂ - 33) := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 5)
    (by norm_num) (by norm_num) hr₁ hr₂]
  rw [stockOwnLossRatio_three_one_five_slice_lt_iff r₂ r₁ hr₂ hr₁]
  constructor <;> intro h <;> nlinarith

/-! ## Rational discriminant witnesses and refuted implications -/

/-- The factored discriminant at `γr = 1/8`, with all loss arithmetic
cleared except for the positive scalar `1147 / 67108864`. -/
theorem stockOwnFoldDiscriminant_three_one_five_slice_eighth_factor (β : ℝ) :
    stockOwnFoldDiscriminant 3 1 (1 / 8) 5 β =
      (1147 / 67108864) *
        (1147 * (β - Real.log 2) ^ 2 - 52 * β * Real.log 2) := by
  rw [stockOwnFoldDiscriminant_eq_factor,
    stockUseLoss_three_one_five_slice_eighth,
    stockHoldLoss_three_one_five_slice_eighth]
  ring

lemma threeOneFiveSlice_eighth_discriminantBracket_pos :
    0 < 1147 * ((1 / 10 : ℝ) - Real.log 2) ^ 2 -
      52 * (1 / 10 : ℝ) * Real.log 2 := by
  have hlo : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  nlinarith [sq_nonneg (Real.log 2 - 69 / 100)]

lemma threeOneFiveSlice_eighth_discriminantBracket_neg :
    1147 * ((3 / 4 : ℝ) - Real.log 2) ^ 2 -
      52 * (3 / 4 : ℝ) * Real.log 2 < 0 := by
  have hlo : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hprod : 0 < (Real.log 2 - 69 / 100) * (7 / 10 - Real.log 2) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- Positive discriminant below `log 2`: the rational strength `1 / 10`
at `γr = 1 / 8`. -/
theorem stockOwnFoldDiscriminant_pos_three_one_five_slice_eighth_one_tenth :
    0 < stockOwnFoldDiscriminant 3 1 (1 / 8) 5 (1 / 10) := by
  rw [stockOwnFoldDiscriminant_three_one_five_slice_eighth_factor]
  exact mul_pos (by norm_num) threeOneFiveSlice_eighth_discriminantBracket_pos

/-- Negative discriminant above `log 2`: the rational strength `3 / 4`
at `γr = 1 / 8`. -/
theorem stockOwnFoldDiscriminant_neg_three_one_five_slice_eighth_three_quarters :
    stockOwnFoldDiscriminant 3 1 (1 / 8) 5 (3 / 4) < 0 := by
  rw [stockOwnFoldDiscriminant_three_one_five_slice_eighth_factor]
  exact mul_neg_of_pos_of_neg (by norm_num)
    threeOneFiveSlice_eighth_discriminantBracket_neg

/-- Positive discriminant and positive strength do not unconditionally imply
`log 2 < β`. -/
theorem not_discriminant_pos_imp_log_two_lt_three_one_five_slice_eighth :
    ¬ (∀ β : ℝ, 0 < β →
      0 < stockOwnFoldDiscriminant 3 1 (1 / 8) 5 β → Real.log 2 < β) := by
  intro h
  have hβ := h (1 / 10) (by norm_num)
    stockOwnFoldDiscriminant_pos_three_one_five_slice_eighth_one_tenth
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  linarith

/-- `log 2 < β` does not unconditionally imply nonnegative discriminant. -/
theorem not_log_two_lt_imp_discriminant_nonneg_three_one_five_slice_eighth :
    ¬ (∀ β : ℝ, Real.log 2 < β →
      0 ≤ stockOwnFoldDiscriminant 3 1 (1 / 8) 5 β) := by
  intro h
  have hlog : Real.log 2 < (3 / 4 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hnn := h (3 / 4) hlog
  have hneg := stockOwnFoldDiscriminant_neg_three_one_five_slice_eighth_three_quarters
  linarith

/-! ## Corrected conditional discriminant laws on the whole slice -/

/-- Above `log 2`, positive discriminant is equivalent to lying strictly above
the upper threshold at every positive discount on this slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_five_slice
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 3 1 r 5 β ↔
      stockOwnFoldStrengthThreshold 3 1 r 5 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 5)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_pos_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt_of_ge (le_of_lt (hlow.trans hβ)))
    · exact h
  · intro h
    exact Or.inr h

/-- Below `log 2`, positive discriminant is equivalent to lying strictly below
the lower threshold at every positive discount on this slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_five_slice
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 3 1 r 5 β ↔
      β < stockOwnFoldLowerStrengthThreshold 3 1 r 5 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 5)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_pos_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt_of_ge (le_of_lt (hβ.trans hup)))
  · intro h
    exact Or.inl h

/-- Above `log 2`, negative discriminant is equivalent to lying strictly below
the upper threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_upper_of_log_two_lt_three_one_five_slice
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    stockOwnFoldDiscriminant 3 1 r 5 β < 0 ↔
      β < stockOwnFoldStrengthThreshold 3 1 r 5 := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 5)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨_, hupper⟩
    exact hupper
  · intro hupper
    exact ⟨hlow.trans hβ, hupper⟩

/-- Below `log 2`, negative discriminant is equivalent to lying strictly above
the lower threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_lower_of_lt_log_two_three_one_five_slice
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    stockOwnFoldDiscriminant 3 1 r 5 β < 0 ↔
      stockOwnFoldLowerStrengthThreshold 3 1 r 5 < β := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 5)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨hlow, _⟩
    exact hlow
  · intro hlow
    exact ⟨hlow, hβ.trans hup⟩

end SafeAgents.StockChain.OwnFixedPoint.ThreeOneFiveSliceConditionalCounterexamples

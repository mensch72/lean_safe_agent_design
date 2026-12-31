import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Rational fold-threshold counterexamples on the slice `(3, 1, 4)`

On the fresh slice `(γh, ζ, η) = (3, 1, 4)`, the pure-loss constants are
`S = 1 / 256` and `c = 1 / 16`.  The pure-loss ratio is

`(16 * r ^ 2 + r + 1) / (256 * r ^ 2 + 256 * r + 1)`.

Its fibres are described exactly by `r₁ = r₂` or
`256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17 = 0`.  In particular, the distinct
positive discounts `1 / 8` and `19 / 16` have the same ratio `11 / 296`, and
therefore the same upper and lower fold thresholds.  The values at `1 / 8`,
`1 / 4` and `1 / 2` reverse direction, refuting monotonicity and antitonicity
of both thresholds.

At `r = 1 / 4` the ratio is the rational square `1 / 36`; the exact thresholds
are `(7 / 5) * log 2` and `(5 / 7) * log 2`.  Rational strengths `1 / 10` and
`4 / 5` give positive and negative discriminants respectively and refute the
over-strong implications across `log 2`.  The corrected laws characterise
threshold comparison by an explicit polynomial sign and discriminant sign by
the appropriate side of `log 2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ThreeOneFourConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(3, 1, 4)` -/

lemma stockLossC_one_four : stockLossC 1 4 = 1 / 16 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_three_one_four : stockLossS 3 1 4 = 1 / 256 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The hypothesis `stockLossC ≤ stockLossS` of the older conditional
comparison law fails on this slice. -/
theorem not_stockLossC_le_stockLossS_three_one_four :
    ¬ stockLossC 1 4 ≤ stockLossS 3 1 4 := by
  rw [stockLossC_one_four, stockLossS_three_one_four]
  norm_num

theorem stockHoldLoss_three_one_four (r : ℝ) :
    stockHoldLoss 3 1 r 4 = (16 * r ^ 2 + r + 1) / 256 := by
  rw [stockHoldLoss_eq_formula, stockLossS_three_one_four,
    stockLossC_one_four]
  ring

theorem stockUseLoss_three_one_four (r : ℝ) :
    stockUseLoss 3 1 r 4 = (256 * r ^ 2 + 256 * r + 1) / 256 := by
  rw [stockUseLoss_eq_formula, stockLossS_three_one_four]
  ring

theorem stockOwnLossRatio_three_one_four (r : ℝ) :
    stockOwnLossRatio 3 1 r 4 =
      (16 * r ^ 2 + r + 1) / (256 * r ^ 2 + 256 * r + 1) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_four, stockUseLoss_three_one_four]
  exact div_div_div_cancel_right₀ (by norm_num : (256 : ℝ) ≠ 0) _ _

lemma threeOneFourLossRatioDenom_pos {r : ℝ} (hr : 0 < r) :
    0 < 256 * r ^ 2 + 256 * r + 1 := by
  nlinarith [sq_nonneg r]

/-! ## Exact fibres of the loss ratio and of both thresholds -/

/-- Two positive real discounts on this slice have the same pure-loss ratio
exactly when they coincide or satisfy the displayed bilinear relation. -/
theorem stockOwnLossRatio_three_one_four_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 4 = stockOwnLossRatio 3 1 r₂ 4 ↔
      r₁ = r₂ ∨ 256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17 = 0 := by
  rw [stockOwnLossRatio_three_one_four, stockOwnLossRatio_three_one_four,
    div_eq_div_iff (ne_of_gt (threeOneFourLossRatioDenom_pos hr₁))
      (ne_of_gt (threeOneFourLossRatioDenom_pos hr₂))]
  have hfac :
      (16 * r₁ ^ 2 + r₁ + 1) * (256 * r₂ ^ 2 + 256 * r₂ + 1) -
        (16 * r₂ ^ 2 + r₂ + 1) * (256 * r₁ ^ 2 + 256 * r₁ + 1) =
        15 * (r₁ - r₂) *
          (256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17) := by ring
  constructor
  · intro h
    have hsub :
        (16 * r₁ ^ 2 + r₁ + 1) * (256 * r₂ ^ 2 + 256 * r₂ + 1) -
          (16 * r₂ ^ 2 + r₂ + 1) * (256 * r₁ ^ 2 + 256 * r₁ + 1) = 0 := by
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
theorem stockOwnFoldStrengthThreshold_three_one_four_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 4 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 4 ↔
      r₁ = r₂ ∨ 256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17 = 0 := by
  rw [stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 4)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_four_eq_iff r₁ r₂ hr₁ hr₂

/-- Equality of the lower fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_four_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 4 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 4 ↔
      r₁ = r₂ ∨ 256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17 = 0 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 4)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_four_eq_iff r₁ r₂ hr₁ hr₂

/-! ## Explicit rational losses, ratios and order reversals -/

lemma stockHoldLoss_three_one_four_eighth :
    stockHoldLoss 3 1 (1 / 8) 4 = 11 / 2048 := by
  rw [stockHoldLoss_three_one_four]
  norm_num

lemma stockUseLoss_three_one_four_eighth :
    stockUseLoss 3 1 (1 / 8) 4 = 37 / 256 := by
  rw [stockUseLoss_three_one_four]
  norm_num

lemma stockHoldLoss_three_one_four_nineteen_sixteenths :
    stockHoldLoss 3 1 (19 / 16) 4 = 99 / 1024 := by
  rw [stockHoldLoss_three_one_four]
  norm_num

lemma stockUseLoss_three_one_four_nineteen_sixteenths :
    stockUseLoss 3 1 (19 / 16) 4 = 333 / 128 := by
  rw [stockUseLoss_three_one_four]
  norm_num

lemma stockHoldLoss_three_one_four_quarter :
    stockHoldLoss 3 1 (1 / 4) 4 = 9 / 1024 := by
  rw [stockHoldLoss_three_one_four]
  norm_num

lemma stockUseLoss_three_one_four_quarter :
    stockUseLoss 3 1 (1 / 4) 4 = 81 / 256 := by
  rw [stockUseLoss_three_one_four]
  norm_num

lemma stockHoldLoss_three_one_four_half :
    stockHoldLoss 3 1 (1 / 2) 4 = 11 / 512 := by
  rw [stockHoldLoss_three_one_four]
  norm_num

lemma stockUseLoss_three_one_four_half :
    stockUseLoss 3 1 (1 / 2) 4 = 193 / 256 := by
  rw [stockUseLoss_three_one_four]
  norm_num

lemma stockOwnLossRatio_three_one_four_eighth :
    stockOwnLossRatio 3 1 (1 / 8) 4 = 11 / 296 := by
  rw [stockOwnLossRatio_three_one_four]
  norm_num

lemma stockOwnLossRatio_three_one_four_nineteen_sixteenths :
    stockOwnLossRatio 3 1 (19 / 16) 4 = 11 / 296 := by
  rw [stockOwnLossRatio_three_one_four]
  norm_num

lemma stockOwnLossRatio_three_one_four_quarter :
    stockOwnLossRatio 3 1 (1 / 4) 4 = 1 / 36 := by
  rw [stockOwnLossRatio_three_one_four]
  norm_num

lemma stockOwnLossRatio_three_one_four_half :
    stockOwnLossRatio 3 1 (1 / 2) 4 = 11 / 386 := by
  rw [stockOwnLossRatio_three_one_four]
  norm_num

lemma stockOwnLossRatio_three_one_four_quarter_lt_eighth :
    stockOwnLossRatio 3 1 (1 / 4) 4 < stockOwnLossRatio 3 1 (1 / 8) 4 := by
  rw [stockOwnLossRatio_three_one_four_quarter,
    stockOwnLossRatio_three_one_four_eighth]
  norm_num

lemma stockOwnLossRatio_three_one_four_quarter_lt_half :
    stockOwnLossRatio 3 1 (1 / 4) 4 < stockOwnLossRatio 3 1 (1 / 2) 4 := by
  rw [stockOwnLossRatio_three_one_four_quarter,
    stockOwnLossRatio_three_one_four_half]
  norm_num

/-! ## Equality and monotonicity counterexamples for both thresholds -/

/-- The distinct positive discounts `1 / 8` and `19 / 16` have the same upper
fold threshold. -/
theorem stockOwnFoldStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths :
    stockOwnFoldStrengthThreshold 3 1 (1 / 8) 4 =
      stockOwnFoldStrengthThreshold 3 1 (19 / 16) 4 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (19 / 16 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_four_eighth,
    stockOwnLossRatio_three_one_four_nineteen_sixteenths]

/-- The same distinct discounts have the same lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 8) 4 =
      stockOwnFoldLowerStrengthThreshold 3 1 (19 / 16) 4 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (19 / 16 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_four_eighth,
    stockOwnLossRatio_three_one_four_nineteen_sixteenths]

theorem stockOwnFoldStrengthThreshold_three_one_four_quarter_lt_eighth :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 4 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 8) 4 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 4 : ℝ)) (γr₂ := (1 / 8 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_four_quarter_lt_eighth

theorem stockOwnFoldStrengthThreshold_three_one_four_quarter_lt_half :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 4 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 2) 4 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 4 : ℝ)) (γr₂ := (1 / 2 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_four_quarter_lt_half

theorem stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_lt_quarter :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 8) 4 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 4 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 8 : ℝ)) (γr₂ := (1 / 4 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_four_quarter_lt_eighth

theorem stockOwnFoldLowerStrengthThreshold_three_one_four_half_lt_quarter :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 4 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 4 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 2 : ℝ)) (γr₂ := (1 / 4 : ℝ)) (η := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_four_quarter_lt_half

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 3 1 r₁ 4 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 4 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 8 : ℝ) = 19 / 16 :=
    (h (1 / 8) (19 / 16) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 3 1 r₁ 4 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 4 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 8 : ℝ) = 19 / 16 :=
    (h (1 / 8) (19 / 16) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths
  norm_num at heq

/-- The equal upper thresholds at `1 / 8 < 19 / 16` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₂ 4 <
        stockOwnFoldStrengthThreshold 3 1 r₁ 4) := by
  intro h
  have hlt := h (1 / 8) (19 / 16) (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal upper thresholds at `1 / 8 < 19 / 16` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictMono_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₁ 4 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 4) := by
  intro h
  have hlt := h (1 / 8) (19 / 16) (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 8 < 19 / 16` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictAnti_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₂ 4 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₁ 4) := by
  intro h
  have hlt := h (1 / 8) (19 / 16) (by norm_num) (by norm_num)
  rw [← stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 8 < 19 / 16` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_three_one_four :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₁ 4 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 4) := by
  intro h
  have hlt := h (1 / 8) (19 / 16) (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_eq_nineteen_sixteenths] at hlt
  exact lt_irrefl _ hlt

/-- The upper threshold strictly decreases from `1 / 8` to `1 / 4`, so it is
not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_four :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 4) := by
  intro hmono
  have hle := hmono (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_four_quarter_lt_eighth) hle

/-- The upper threshold strictly increases from `1 / 4` to `1 / 2`, so it is
not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_four :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 4) := by
  intro hanti
  have hle := hanti (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_four_quarter_lt_half) hle

/-- The lower threshold strictly increases from `1 / 8` to `1 / 4`, so it is
not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_four :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 4) := by
  intro hanti
  have hle := hanti (show (1 / 8 : ℝ) ≤ 1 / 4 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_four_eighth_lt_quarter) hle

/-- The lower threshold strictly decreases from `1 / 4` to `1 / 2`, so it is
not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_four :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 4) := by
  intro hmono
  have hle := hmono (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_four_half_lt_quarter) hle

/-! ## Corrected polynomial comparison laws -/

/-- On positive discounts, strict comparison of the loss ratios is exactly
the displayed polynomial sign condition. -/
theorem stockOwnLossRatio_three_one_four_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 4 < stockOwnLossRatio 3 1 r₂ 4 ↔
      (r₁ - r₂) * (256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17) < 0 := by
  rw [stockOwnLossRatio_three_one_four, stockOwnLossRatio_three_one_four,
    div_lt_div_iff₀ (threeOneFourLossRatioDenom_pos hr₁)
      (threeOneFourLossRatioDenom_pos hr₂)]
  have hfac :
      (16 * r₁ ^ 2 + r₁ + 1) * (256 * r₂ ^ 2 + 256 * r₂ + 1) -
        (16 * r₂ ^ 2 + r₂ + 1) * (256 * r₁ ^ 2 + 256 * r₁ + 1) =
        15 * (r₁ - r₂) *
          (256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17) := by ring
  constructor <;> intro h <;> nlinarith [hfac]

/-- Corrected upper-threshold comparison law on this slice: no hypothesis
relating `stockLossC` and `stockLossS` is needed. -/
theorem stockOwnFoldStrengthThreshold_three_one_four_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 4 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 4 ↔
      (r₁ - r₂) * (256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17) < 0 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 4)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_four_lt_iff r₁ r₂ hr₁ hr₂

/-- Corrected lower-threshold comparison law on this slice, with the
opposite polynomial sign from the upper threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_four_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 4 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 4 ↔
      0 < (r₁ - r₂) * (256 * r₁ * r₂ - 16 * r₁ - 16 * r₂ - 17) := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 4)
    (by norm_num) (by norm_num) hr₁ hr₂]
  rw [stockOwnLossRatio_three_one_four_lt_iff r₂ r₁ hr₂ hr₁]
  constructor <;> intro h <;> nlinarith

/-! ## Exact rational-square threshold values at `γr = 1 / 4` -/

theorem stockOwnFoldStrengthThreshold_three_one_four_quarter_value :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 4 = Real.log 2 * (7 / 5) := by
  have hH : 0 ≤ stockHoldLoss 3 1 (1 / 4) 4 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 (1 / 4) 4 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_four_quarter]
  norm_num
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_four_quarter_value :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 4 = Real.log 2 * (5 / 7) := by
  have hH : 0 ≤ stockHoldLoss 3 1 (1 / 4) 4 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 (1 / 4) 4 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_four_quarter]
  norm_num
  ring

theorem stockOwnFoldThresholdGap_three_one_four_quarter :
    stockOwnFoldStrengthThreshold 3 1 (1 / 4) 4 -
        stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 4 =
      (24 / 35) * Real.log 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_four_quarter_value,
    stockOwnFoldLowerStrengthThreshold_three_one_four_quarter_value]
  ring

/-! ## Rational discriminant witnesses and refuted implications -/

/-- At `γr = 1 / 4`, the lower threshold is strictly above `1 / 10`. -/
theorem one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_four_quarter :
    (1 / 10 : ℝ) < stockOwnFoldLowerStrengthThreshold 3 1 (1 / 4) 4 := by
  rw [stockOwnFoldLowerStrengthThreshold_three_one_four_quarter_value]
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  calc
    (1 / 10 : ℝ) < (693 / 1000) * (5 / 7) := by norm_num
    _ < Real.log 2 * (5 / 7) := mul_lt_mul_of_pos_right hlog (by norm_num)

/-- At `γr = 1 / 4`, the upper threshold is strictly above `4 / 5`. -/
theorem four_fifths_lt_stockOwnFoldStrengthThreshold_three_one_four_quarter :
    (4 / 5 : ℝ) < stockOwnFoldStrengthThreshold 3 1 (1 / 4) 4 := by
  rw [stockOwnFoldStrengthThreshold_three_one_four_quarter_value]
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  calc
    (4 / 5 : ℝ) < (693 / 1000) * (7 / 5) := by norm_num
    _ < Real.log 2 * (7 / 5) := mul_lt_mul_of_pos_right hlog (by norm_num)

/-- Positive discriminant below `log 2`: the rational strength `1 / 10`
lies below the lower threshold. -/
theorem stockOwnFoldDiscriminant_pos_three_one_four_quarter_one_tenth :
    0 < stockOwnFoldDiscriminant 3 1 (1 / 4) 4 (1 / 10) := by
  apply (stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) (1 / 10)).2
  exact Or.inl one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_four_quarter

/-- Negative discriminant above `log 2`: the rational strength `4 / 5` lies
strictly between the two thresholds. -/
theorem stockOwnFoldDiscriminant_neg_three_one_four_quarter_four_fifths :
    stockOwnFoldDiscriminant 3 1 (1 / 4) 4 (4 / 5) < 0 := by
  apply (stockOwnFoldDiscriminant_neg_iff
    (by norm_num) (by norm_num) (by norm_num) (4 / 5)).2
  constructor
  · have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
      (γh := 3) (ζ := 1) (γr := (1 / 4 : ℝ)) (η := 4)
      (by norm_num) (by norm_num) (by norm_num)
    have hlog : Real.log 2 < (4 / 5 : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith
  · exact four_fifths_lt_stockOwnFoldStrengthThreshold_three_one_four_quarter

/-- Positive discriminant and positive strength do not unconditionally imply
`log 2 < β`. -/
theorem not_discriminant_pos_imp_log_two_lt_three_one_four_quarter :
    ¬ (∀ β : ℝ, 0 < β →
      0 < stockOwnFoldDiscriminant 3 1 (1 / 4) 4 β → Real.log 2 < β) := by
  intro h
  have hβ := h (1 / 10) (by norm_num)
    stockOwnFoldDiscriminant_pos_three_one_four_quarter_one_tenth
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- `log 2 < β` does not unconditionally imply nonnegative discriminant. -/
theorem not_log_two_lt_imp_discriminant_nonneg_three_one_four_quarter :
    ¬ (∀ β : ℝ, Real.log 2 < β →
      0 ≤ stockOwnFoldDiscriminant 3 1 (1 / 4) 4 β) := by
  intro h
  have hnn := h (4 / 5) (by linarith [Real.log_two_lt_d9])
  have hneg := stockOwnFoldDiscriminant_neg_three_one_four_quarter_four_fifths
  linarith

/-! ## Corrected conditional discriminant laws on the whole slice -/

/-- Above `log 2`, positive discriminant is equivalent to lying strictly above
the upper threshold at every positive discount on this slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_four
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 3 1 r 4 β ↔
      stockOwnFoldStrengthThreshold 3 1 r 4 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 4)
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
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_four
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 3 1 r 4 β ↔
      β < stockOwnFoldLowerStrengthThreshold 3 1 r 4 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 4)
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
theorem stockOwnFoldDiscriminant_neg_iff_upper_of_log_two_lt_three_one_four
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    stockOwnFoldDiscriminant 3 1 r 4 β < 0 ↔
      β < stockOwnFoldStrengthThreshold 3 1 r 4 := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 4)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨_, hupper⟩
    exact hupper
  · intro hupper
    exact ⟨hlow.trans hβ, hupper⟩

/-- Below `log 2`, negative discriminant is equivalent to lying strictly above
the lower threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_lower_of_lt_log_two_three_one_four
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    stockOwnFoldDiscriminant 3 1 r 4 β < 0 ↔
      stockOwnFoldLowerStrengthThreshold 3 1 r 4 < β := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 4)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨hlow, _⟩
    exact hlow
  · intro hlow
    exact ⟨hlow, hβ.trans hup⟩

end SafeAgents.StockChain.OwnFixedPoint.ThreeOneFourConditionalCounterexamples

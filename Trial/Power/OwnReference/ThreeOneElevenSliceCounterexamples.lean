import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Rational fold-threshold counterexamples on the slice `(3, 1, 11)`

On the fresh slice `(γh, ζ, η) = (3, 1, 11)`, the pure-loss constants are
`S = 1 / 4194304` and `c = 1 / 2048`.  The pure-loss ratio is

`(2048 * r ^ 2 + r + 1) / (4194304 * r ^ 2 + 4194304 * r + 1)`.

Its fibres are described exactly by `r₁ = r₂` or
`4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049 = 0`.  The distinct positive
discounts `1 / 256` and `2057 / 14336` have the same ratio `265 / 4210944`, and
hence the same upper and lower fold thresholds.  At `1 / 64`, `1 / 32` and
`1 / 16` the ratios are respectively `97 / 4259904`, `97 / 4325408` and
`145 / 4456464`, so the ratio and both thresholds reverse direction.  These
values refute unconditional injectivity, strict monotonicity, strict
antitonicity, monotonicity and antitonicity.  The corrected polynomial
comparison laws and the conditional discriminant laws are proved without any
hypothesis relating the two pure-loss constants.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ThreeOneElevenSliceConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(3, 1, 11)` -/

lemma stockLossC_three_one_eleven_slice : stockLossC 1 11 = 1 / 2048 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_three_one_eleven_slice : stockLossS 3 1 11 = 1 / 4194304 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The hypothesis `stockLossC ≤ stockLossS` of the older conditional
comparison law fails on this slice. -/
theorem not_stockLossC_le_stockLossS_three_one_eleven_slice :
    ¬ stockLossC 1 11 ≤ stockLossS 3 1 11 := by
  rw [stockLossC_three_one_eleven_slice, stockLossS_three_one_eleven_slice]
  norm_num

theorem stockHoldLoss_three_one_eleven_slice (r : ℝ) :
    stockHoldLoss 3 1 r 11 = (2048 * r ^ 2 + r + 1) / 4194304 := by
  rw [stockHoldLoss_eq_formula, stockLossS_three_one_eleven_slice,
    stockLossC_three_one_eleven_slice]
  ring

theorem stockUseLoss_three_one_eleven_slice (r : ℝ) :
    stockUseLoss 3 1 r 11 = (4194304 * r ^ 2 + 4194304 * r + 1) / 4194304 := by
  rw [stockUseLoss_eq_formula, stockLossS_three_one_eleven_slice]
  ring

theorem stockOwnLossRatio_three_one_eleven_slice (r : ℝ) :
    stockOwnLossRatio 3 1 r 11 =
      (2048 * r ^ 2 + r + 1) / (4194304 * r ^ 2 + 4194304 * r + 1) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_eleven_slice, stockUseLoss_three_one_eleven_slice]
  exact div_div_div_cancel_right₀ (by norm_num : (4194304 : ℝ) ≠ 0) _ _

lemma threeOneElevenSliceLossRatioDenom_pos {r : ℝ} (hr : 0 < r) :
    0 < 4194304 * r ^ 2 + 4194304 * r + 1 := by
  nlinarith [sq_nonneg r]

/-! ## Exact fibres of the loss ratio and of both thresholds -/

/-- Two positive real discounts on this slice have the same pure-loss ratio
exactly when they coincide or satisfy the displayed bilinear relation. -/
theorem stockOwnLossRatio_three_one_eleven_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 11 = stockOwnLossRatio 3 1 r₂ 11 ↔
      r₁ = r₂ ∨ 4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049 = 0 := by
  rw [stockOwnLossRatio_three_one_eleven_slice, stockOwnLossRatio_three_one_eleven_slice,
    div_eq_div_iff (ne_of_gt (threeOneElevenSliceLossRatioDenom_pos hr₁))
      (ne_of_gt (threeOneElevenSliceLossRatioDenom_pos hr₂))]
  have hfac :
      (2048 * r₁ ^ 2 + r₁ + 1) * (4194304 * r₂ ^ 2 + 4194304 * r₂ + 1) -
        (2048 * r₂ ^ 2 + r₂ + 1) * (4194304 * r₁ ^ 2 + 4194304 * r₁ + 1) =
        2047 * (r₁ - r₂) *
          (4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049) := by ring
  constructor
  · intro h
    have hsub :
        (2048 * r₁ ^ 2 + r₁ + 1) * (4194304 * r₂ ^ 2 + 4194304 * r₂ + 1) -
          (2048 * r₂ ^ 2 + r₂ + 1) * (4194304 * r₁ ^ 2 + 4194304 * r₁ + 1) = 0 := by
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
theorem stockOwnFoldStrengthThreshold_three_one_eleven_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 11 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 11 ↔
      r₁ = r₂ ∨ 4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049 = 0 := by
  rw [stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 11)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_eleven_slice_eq_iff r₁ r₂ hr₁ hr₂

/-- Equality of the lower fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 11 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 11 ↔
      r₁ = r₂ ∨ 4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049 = 0 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 11)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_eleven_slice_eq_iff r₁ r₂ hr₁ hr₂

/-! ## Explicit rational losses, ratios and order reversals -/

lemma stockHoldLoss_three_one_eleven_slice_twohundredfiftysixth :
    stockHoldLoss 3 1 (1 / 256) 11 = 265 / 1073741824 := by
  rw [stockHoldLoss_three_one_eleven_slice]
  norm_num

lemma stockUseLoss_three_one_eleven_slice_twohundredfiftysixth :
    stockUseLoss 3 1 (1 / 256) 11 = 16449 / 4194304 := by
  rw [stockUseLoss_three_one_eleven_slice]
  norm_num

lemma stockHoldLoss_three_one_eleven_slice_equal_partner :
    stockHoldLoss 3 1 (2057 / 14336) 11 = 271625 / 26306674688 := by
  rw [stockHoldLoss_three_one_eleven_slice]
  norm_num

lemma stockUseLoss_three_one_eleven_slice_equal_partner :
    stockUseLoss 3 1 (2057 / 14336) 11 = 16860225 / 102760448 := by
  rw [stockUseLoss_three_one_eleven_slice]
  norm_num

lemma stockHoldLoss_three_one_eleven_slice_sixtyfourth :
    stockHoldLoss 3 1 (1 / 64) 11 = 97 / 268435456 := by
  rw [stockHoldLoss_three_one_eleven_slice]
  norm_num

lemma stockUseLoss_three_one_eleven_slice_sixtyfourth :
    stockUseLoss 3 1 (1 / 64) 11 = 66561 / 4194304 := by
  rw [stockUseLoss_three_one_eleven_slice]
  norm_num

lemma stockHoldLoss_three_one_eleven_slice_thirtysecond :
    stockHoldLoss 3 1 (1 / 32) 11 = 97 / 134217728 := by
  rw [stockHoldLoss_three_one_eleven_slice]
  norm_num

lemma stockUseLoss_three_one_eleven_slice_thirtysecond :
    stockUseLoss 3 1 (1 / 32) 11 = 135169 / 4194304 := by
  rw [stockUseLoss_three_one_eleven_slice]
  norm_num

lemma stockHoldLoss_three_one_eleven_slice_sixteenth :
    stockHoldLoss 3 1 (1 / 16) 11 = 145 / 67108864 := by
  rw [stockHoldLoss_three_one_eleven_slice]
  norm_num

lemma stockUseLoss_three_one_eleven_slice_sixteenth :
    stockUseLoss 3 1 (1 / 16) 11 = 278529 / 4194304 := by
  rw [stockUseLoss_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_twohundredfiftysixth :
    stockOwnLossRatio 3 1 (1 / 256) 11 = 265 / 4210944 := by
  rw [stockOwnLossRatio_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_equal_partner :
    stockOwnLossRatio 3 1 (2057 / 14336) 11 = 265 / 4210944 := by
  rw [stockOwnLossRatio_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_sixtyfourth :
    stockOwnLossRatio 3 1 (1 / 64) 11 = 97 / 4259904 := by
  rw [stockOwnLossRatio_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_thirtysecond :
    stockOwnLossRatio 3 1 (1 / 32) 11 = 97 / 4325408 := by
  rw [stockOwnLossRatio_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_sixteenth :
    stockOwnLossRatio 3 1 (1 / 16) 11 = 145 / 4456464 := by
  rw [stockOwnLossRatio_three_one_eleven_slice]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixtyfourth :
    stockOwnLossRatio 3 1 (1 / 32) 11 < stockOwnLossRatio 3 1 (1 / 64) 11 := by
  rw [stockOwnLossRatio_three_one_eleven_slice_thirtysecond,
    stockOwnLossRatio_three_one_eleven_slice_sixtyfourth]
  norm_num

lemma stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixteenth :
    stockOwnLossRatio 3 1 (1 / 32) 11 < stockOwnLossRatio 3 1 (1 / 16) 11 := by
  rw [stockOwnLossRatio_three_one_eleven_slice_thirtysecond,
    stockOwnLossRatio_three_one_eleven_slice_sixteenth]
  norm_num

/-! ## Equality and monotonicity counterexamples for both thresholds -/

/-- The distinct positive discounts `1 / 256` and `2057 / 14336` have the same
upper fold threshold. -/
theorem stockOwnFoldStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner :
    stockOwnFoldStrengthThreshold 3 1 (1 / 256) 11 =
      stockOwnFoldStrengthThreshold 3 1 (2057 / 14336) 11 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 256 : ℝ))
    (γr₂ := (2057 / 14336 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_eleven_slice_twohundredfiftysixth,
    stockOwnLossRatio_three_one_eleven_slice_equal_partner]

/-- The same distinct discounts have the same lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 256) 11 =
      stockOwnFoldLowerStrengthThreshold 3 1 (2057 / 14336) 11 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 3) (ζ := 1) (γr₁ := (1 / 256 : ℝ))
    (γr₂ := (2057 / 14336 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_eleven_slice_twohundredfiftysixth,
    stockOwnLossRatio_three_one_eleven_slice_equal_partner]

theorem stockOwnFoldStrengthThreshold_three_one_eleven_slice_thirtysecond_lt_sixtyfourth :
    stockOwnFoldStrengthThreshold 3 1 (1 / 32) 11 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 64) 11 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 32 : ℝ)) (γr₂ := (1 / 64 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixtyfourth

theorem stockOwnFoldStrengthThreshold_three_one_eleven_slice_thirtysecond_lt_sixteenth :
    stockOwnFoldStrengthThreshold 3 1 (1 / 32) 11 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 16) 11 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 32 : ℝ)) (γr₂ := (1 / 16 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixteenth

theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_sixteenth_lt_thirtysecond :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 16) 11 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 32) 11 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 16 : ℝ)) (γr₂ := (1 / 32 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixteenth

theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_sixtyfourth_lt_thirtysecond :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 64) 11 <
      stockOwnFoldLowerStrengthThreshold 3 1 (1 / 32) 11 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := (1 / 64 : ℝ)) (γr₂ := (1 / 32 : ℝ)) (η := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixtyfourth

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 3 1 r₁ 11 =
        stockOwnFoldStrengthThreshold 3 1 r₂ 11 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 256 : ℝ) = 2057 / 14336 :=
    (h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 3 1 r₁ 11 =
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 11 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 256 : ℝ) = 2057 / 14336 :=
    (h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner
  norm_num at heq

/-- Equality of loss ratios does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnLossRatio_eq_iff_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnLossRatio 3 1 r₁ 11 = stockOwnLossRatio 3 1 r₂ 11 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 / 256 : ℝ) = 2057 / 14336 :=
    (h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)).1 (by
      rw [stockOwnLossRatio_three_one_eleven_slice_twohundredfiftysixth,
        stockOwnLossRatio_three_one_eleven_slice_equal_partner])
  norm_num at heq

/-- The equal upper thresholds at `1 / 256 < 2057 / 14336` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₂ 11 <
        stockOwnFoldStrengthThreshold 3 1 r₁ 11) := by
  intro h
  have hlt := h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner] at hlt
  exact lt_irrefl _ hlt

/-- The equal upper thresholds at `1 / 256 < 2057 / 14336` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictMono_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 3 1 r₁ 11 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 11) := by
  intro h
  have hlt := h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 256 < 2057 / 14336` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictAnti_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₂ 11 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₁ 11) := by
  intro h
  have hlt := h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)
  rw [← stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 / 256 < 2057 / 14336` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_three_one_eleven_slice :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 r₁ 11 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 11) := by
  intro h
  have hlt := h (1 / 256) (2057 / 14336) (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_twohundredfiftysixth_eq_equal_partner] at hlt
  exact lt_irrefl _ hlt

/-- The upper threshold strictly increases from `1 / 32` to `1 / 16`, so it
is not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_eleven_slice :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 11) := by
  intro hanti
  have hle := hanti (show (1 / 32 : ℝ) ≤ 1 / 16 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_eleven_slice_thirtysecond_lt_sixteenth) hle

/-- The upper threshold strictly decreases from `1 / 64` to `1 / 32`, so it
is not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_eleven_slice :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 3 1 r 11) := by
  intro hmono
  have hle := hmono (show (1 / 64 : ℝ) ≤ 1 / 32 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldStrengthThreshold_three_one_eleven_slice_thirtysecond_lt_sixtyfourth) hle

/-- The lower threshold strictly increases from `1 / 64` to `1 / 32`, so it
is not antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_eleven_slice :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 11) := by
  intro hanti
  have hle := hanti (show (1 / 64 : ℝ) ≤ 1 / 32 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_sixtyfourth_lt_thirtysecond) hle

/-- The lower threshold strictly decreases from `1 / 32` to `1 / 16`, so it
is not monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_eleven_slice :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 3 1 r 11) := by
  intro hmono
  have hle := hmono (show (1 / 32 : ℝ) ≤ 1 / 16 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_sixteenth_lt_thirtysecond) hle

/-- The pure-loss ratio itself is monotone in neither direction. -/
theorem not_monotone_stockOwnLossRatio_gammaR_three_one_eleven_slice :
    ¬ Monotone (fun r : ℝ => stockOwnLossRatio 3 1 r 11) := by
  intro hmono
  have hle := hmono (show (1 / 64 : ℝ) ≤ 1 / 32 by norm_num)
  exact (not_le_of_gt stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixtyfourth) hle

theorem not_antitone_stockOwnLossRatio_gammaR_three_one_eleven_slice :
    ¬ Antitone (fun r : ℝ => stockOwnLossRatio 3 1 r 11) := by
  intro hanti
  have hle := hanti (show (1 / 32 : ℝ) ≤ 1 / 16 by norm_num)
  exact (not_le_of_gt stockOwnLossRatio_three_one_eleven_slice_thirtysecond_lt_sixteenth) hle

/-! ## Corrected polynomial comparison laws -/

/-- On positive discounts, strict comparison of the loss ratios is exactly
the displayed polynomial sign condition. -/
theorem stockOwnLossRatio_three_one_eleven_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 3 1 r₁ 11 < stockOwnLossRatio 3 1 r₂ 11 ↔
      (r₁ - r₂) * (4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049) < 0 := by
  rw [stockOwnLossRatio_three_one_eleven_slice, stockOwnLossRatio_three_one_eleven_slice,
    div_lt_div_iff₀ (threeOneElevenSliceLossRatioDenom_pos hr₁)
      (threeOneElevenSliceLossRatioDenom_pos hr₂)]
  have hfac :
      (2048 * r₁ ^ 2 + r₁ + 1) * (4194304 * r₂ ^ 2 + 4194304 * r₂ + 1) -
        (2048 * r₂ ^ 2 + r₂ + 1) * (4194304 * r₁ ^ 2 + 4194304 * r₁ + 1) =
        2047 * (r₁ - r₂) *
          (4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049) := by ring
  constructor <;> intro h <;> nlinarith [hfac]

/-- Corrected upper-threshold comparison law on this slice: no hypothesis
relating `stockLossC` and `stockLossS` is needed. -/
theorem stockOwnFoldStrengthThreshold_three_one_eleven_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 3 1 r₁ 11 <
        stockOwnFoldStrengthThreshold 3 1 r₂ 11 ↔
      (r₁ - r₂) * (4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049) < 0 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 11)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_three_one_eleven_slice_lt_iff r₁ r₂ hr₁ hr₂

/-- Corrected lower-threshold comparison law on this slice, with the
opposite polynomial sign from the upper threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_eleven_slice_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 3 1 r₁ 11 <
        stockOwnFoldLowerStrengthThreshold 3 1 r₂ 11 ↔
      0 < (r₁ - r₂) * (4194304 * r₁ * r₂ - 2048 * r₁ - 2048 * r₂ - 2049) := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 3) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 11)
    (by norm_num) (by norm_num) hr₁ hr₂]
  rw [stockOwnLossRatio_three_one_eleven_slice_lt_iff r₂ r₁ hr₂ hr₁]
  constructor <;> intro h <;> nlinarith

/-! ## Corrected conditional discriminant laws on the whole slice -/

/-- Above `log 2`, positive discriminant is equivalent to lying strictly above
the upper threshold at every positive discount on this slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_eleven_slice
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 3 1 r 11 β ↔
      stockOwnFoldStrengthThreshold 3 1 r 11 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 11)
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
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_eleven_slice
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 3 1 r 11 β ↔
      β < stockOwnFoldLowerStrengthThreshold 3 1 r 11 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 11)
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
theorem stockOwnFoldDiscriminant_neg_iff_upper_of_log_two_lt_three_one_eleven_slice
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    stockOwnFoldDiscriminant 3 1 r 11 β < 0 ↔
      β < stockOwnFoldStrengthThreshold 3 1 r 11 := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := r) (η := 11)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨_, hupper⟩
    exact hupper
  · intro hupper
    exact ⟨hlow.trans hβ, hupper⟩

/-- Below `log 2`, negative discriminant is equivalent to lying strictly above
the lower threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_lower_of_lt_log_two_three_one_eleven_slice
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    stockOwnFoldDiscriminant 3 1 r 11 β < 0 ↔
      stockOwnFoldLowerStrengthThreshold 3 1 r 11 < β := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := r) (η := 11)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨hlow, _⟩
    exact hlow
  · intro hlow
    exact ⟨hlow, hβ.trans hup⟩

end SafeAgents.StockChain.OwnFixedPoint.ThreeOneElevenSliceConditionalCounterexamples

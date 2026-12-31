import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Rational fold-threshold counterexamples on the slice `(2, 2, 2)`

On the fresh slice `(γh, ζ, η) = (2, 2, 2)`, the loss constants are
`S = 1/5` and `c = 1/2`.  The pure-loss ratio is
`(5 * r^2 + 2 * r + 2) / (10 * r^2 + 10 * r + 2)`.  Its fibres are
described exactly by `r₁ = r₂` or
`15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8 = 0`.
In particular, the distinct positive discounts `1` and `13/10` have the
same ratio `9/22`, while the values at `1/2`, `1`, and `2` reverse direction.
These rational witnesses refute unconditional equality and monotonicity laws
for both fold thresholds.  The corrected laws characterise threshold
behaviour by the loss ratio and discriminant sign by the appropriate side of
`log 2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaTwoTwoTwoConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(2, 2, 2)` -/

lemma stockLossC_two_two : stockLossC 2 2 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_two_two_two : stockLossS 2 2 2 = 1 / 5 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- The hypothesis `stockLossC ≤ stockLossS` of the older conditional
comparison law fails on this slice. -/
theorem not_stockLossC_le_stockLossS_two_two_two :
    ¬ stockLossC 2 2 ≤ stockLossS 2 2 2 := by
  rw [stockLossC_two_two, stockLossS_two_two_two]
  norm_num

theorem stockHoldLoss_two_two_two (r : ℝ) :
    stockHoldLoss 2 2 r 2 = (5 * r ^ 2 + 2 * r + 2) / 10 := by
  rw [stockHoldLoss_eq_formula, stockLossS_two_two_two, stockLossC_two_two]
  ring

theorem stockUseLoss_two_two_two (r : ℝ) :
    stockUseLoss 2 2 r 2 = (10 * r ^ 2 + 10 * r + 2) / 10 := by
  rw [stockUseLoss_eq_formula, stockLossS_two_two_two]
  ring

theorem stockOwnLossRatio_two_two_two (r : ℝ) :
    stockOwnLossRatio 2 2 r 2 =
      (5 * r ^ 2 + 2 * r + 2) / (10 * r ^ 2 + 10 * r + 2) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_two_two_two, stockUseLoss_two_two_two]
  exact div_div_div_cancel_right₀ (by norm_num : (10 : ℝ) ≠ 0) _ _

lemma zetaTwoTwoTwoLossRatioDenom_pos {r : ℝ} (hr : 0 < r) :
    0 < 10 * r ^ 2 + 10 * r + 2 := by
  nlinarith [sq_nonneg r]

/-! ## Exact fibres of the loss ratio -/

/-- Two positive real discounts on this slice have the same pure-loss ratio
exactly when they coincide or satisfy the displayed bilinear relation. -/
theorem stockOwnLossRatio_two_two_two_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 2 2 r₁ 2 = stockOwnLossRatio 2 2 r₂ 2 ↔
      r₁ = r₂ ∨ 15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8 = 0 := by
  rw [stockOwnLossRatio_two_two_two, stockOwnLossRatio_two_two_two,
    div_eq_div_iff (ne_of_gt (zetaTwoTwoTwoLossRatioDenom_pos hr₁))
      (ne_of_gt (zetaTwoTwoTwoLossRatioDenom_pos hr₂))]
  have hfac :
      (5 * r₁ ^ 2 + 2 * r₁ + 2) * (10 * r₂ ^ 2 + 10 * r₂ + 2) -
        (5 * r₂ ^ 2 + 2 * r₂ + 2) * (10 * r₁ ^ 2 + 10 * r₁ + 2) =
        2 * (r₁ - r₂) * (15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8) := by ring
  constructor
  · intro h
    have hsub :
        (5 * r₁ ^ 2 + 2 * r₁ + 2) * (10 * r₂ ^ 2 + 10 * r₂ + 2) -
          (5 * r₂ ^ 2 + 2 * r₂ + 2) * (10 * r₁ ^ 2 + 10 * r₁ + 2) = 0 := by
      linarith
    rw [hfac] at hsub
    rcases mul_eq_zero.mp hsub with hleft | hright
    · left
      linarith
    · exact Or.inr hright
  · intro h
    rw [← sub_eq_zero, hfac]
    rcases h with rfl | h
    · ring
    · rw [h]
      ring

/-- Equality of the upper fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldStrengthThreshold_two_two_two_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 2 2 r₁ 2 =
        stockOwnFoldStrengthThreshold 2 2 r₂ 2 ↔
      r₁ = r₂ ∨ 15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8 = 0 := by
  rw [stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 2) (γr₁ := r₁) (γr₂ := r₂) (η := 2)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_two_two_eq_iff r₁ r₂ hr₁ hr₂

/-- Equality of the lower fold thresholds is exactly the same fibre relation. -/
theorem stockOwnFoldLowerStrengthThreshold_two_two_two_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 2 2 r₁ 2 =
        stockOwnFoldLowerStrengthThreshold 2 2 r₂ 2 ↔
      r₁ = r₂ ∨ 15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8 = 0 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 2) (γr₁ := r₁) (γr₂ := r₂) (η := 2)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_two_two_eq_iff r₁ r₂ hr₁ hr₂

/-! ## Explicit rational values -/

lemma stockOwnLossRatio_two_two_two_half :
    stockOwnLossRatio 2 2 (1 / 2) 2 = 17 / 38 := by
  rw [stockOwnLossRatio_two_two_two]
  norm_num

lemma stockOwnLossRatio_two_two_two_one :
    stockOwnLossRatio 2 2 1 2 = 9 / 22 := by
  rw [stockOwnLossRatio_two_two_two]
  norm_num

lemma stockOwnLossRatio_two_two_two_thirteen_tenths :
    stockOwnLossRatio 2 2 (13 / 10) 2 = 9 / 22 := by
  rw [stockOwnLossRatio_two_two_two]
  norm_num

lemma stockOwnLossRatio_two_two_two_two :
    stockOwnLossRatio 2 2 2 2 = 13 / 31 := by
  rw [stockOwnLossRatio_two_two_two]
  norm_num

lemma stockOwnLossRatio_two_two_two_one_lt_half :
    stockOwnLossRatio 2 2 1 2 < stockOwnLossRatio 2 2 (1 / 2) 2 := by
  rw [stockOwnLossRatio_two_two_two_one, stockOwnLossRatio_two_two_two_half]
  norm_num

lemma stockOwnLossRatio_two_two_two_one_lt_two :
    stockOwnLossRatio 2 2 1 2 < stockOwnLossRatio 2 2 2 2 := by
  rw [stockOwnLossRatio_two_two_two_one, stockOwnLossRatio_two_two_two_two]
  norm_num

/-! ## Equality and order counterexamples for both thresholds -/

/-- The distinct positive discounts `1` and `13/10` have the same upper
fold threshold. -/
theorem stockOwnFoldStrengthThreshold_two_two_two_one_eq_thirteen_tenths :
    stockOwnFoldStrengthThreshold 2 2 1 2 =
      stockOwnFoldStrengthThreshold 2 2 (13 / 10) 2 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 2) (γr₁ := 1) (γr₂ := (13 / 10 : ℝ)) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_two_two_two_one,
    stockOwnLossRatio_two_two_two_thirteen_tenths]

/-- The same distinct discounts have the same lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_two_two_two_one_eq_thirteen_tenths :
    stockOwnFoldLowerStrengthThreshold 2 2 1 2 =
      stockOwnFoldLowerStrengthThreshold 2 2 (13 / 10) 2 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 2) (γr₁ := 1) (γr₂ := (13 / 10 : ℝ)) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_two_two_two_one,
    stockOwnLossRatio_two_two_two_thirteen_tenths]

theorem stockOwnFoldStrengthThreshold_two_two_two_one_lt_half :
    stockOwnFoldStrengthThreshold 2 2 1 2 <
      stockOwnFoldStrengthThreshold 2 2 (1 / 2) 2 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 2) (γr₁ := 1) (γr₂ := (1 / 2 : ℝ)) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_two_two_one_lt_half

theorem stockOwnFoldStrengthThreshold_two_two_two_one_lt_two :
    stockOwnFoldStrengthThreshold 2 2 1 2 <
      stockOwnFoldStrengthThreshold 2 2 2 2 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 2) (γr₁ := 1) (γr₂ := 2) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_two_two_one_lt_two

theorem stockOwnFoldLowerStrengthThreshold_two_two_two_half_lt_one :
    stockOwnFoldLowerStrengthThreshold 2 2 (1 / 2) 2 <
      stockOwnFoldLowerStrengthThreshold 2 2 1 2 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 2) (γr₁ := (1 / 2 : ℝ)) (γr₂ := 1) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_two_two_one_lt_half

theorem stockOwnFoldLowerStrengthThreshold_two_two_two_two_lt_one :
    stockOwnFoldLowerStrengthThreshold 2 2 2 2 <
      stockOwnFoldLowerStrengthThreshold 2 2 1 2 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 2) (γr₁ := 2) (γr₂ := 1) (η := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_two_two_one_lt_two

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 2 2 r₁ 2 =
        stockOwnFoldStrengthThreshold 2 2 r₂ 2 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 : ℝ) = 13 / 10 :=
    (h 1 (13 / 10) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_two_two_two_one_eq_thirteen_tenths
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 2 2 r₁ 2 =
        stockOwnFoldLowerStrengthThreshold 2 2 r₂ 2 ↔ r₁ = r₂)) := by
  intro h
  have heq : (1 : ℝ) = 13 / 10 :=
    (h 1 (13 / 10) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_two_two_two_one_eq_thirteen_tenths
  norm_num at heq

/-- The equal upper thresholds at `1 < 13/10` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 2 2 r₂ 2 <
        stockOwnFoldStrengthThreshold 2 2 r₁ 2) := by
  intro h
  have hlt := h 1 (13 / 10) (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_two_two_two_one_eq_thirteen_tenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal upper thresholds at `1 < 13/10` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictMono_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 2 2 r₁ 2 <
        stockOwnFoldStrengthThreshold 2 2 r₂ 2) := by
  intro h
  have hlt := h 1 (13 / 10) (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_two_two_two_one_eq_thirteen_tenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 < 13/10` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictAnti_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 2 2 r₂ 2 <
        stockOwnFoldLowerStrengthThreshold 2 2 r₁ 2) := by
  intro h
  have hlt := h 1 (13 / 10) (by norm_num) (by norm_num)
  rw [← stockOwnFoldLowerStrengthThreshold_two_two_two_one_eq_thirteen_tenths] at hlt
  exact lt_irrefl _ hlt

/-- The equal lower thresholds at `1 < 13/10` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_two_two_two :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 2 2 r₁ 2 <
        stockOwnFoldLowerStrengthThreshold 2 2 r₂ 2) := by
  intro h
  have hlt := h 1 (13 / 10) (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_two_two_two_one_eq_thirteen_tenths] at hlt
  exact lt_irrefl _ hlt

/-- The upper threshold strictly decreases from `1/2` to `1`, so it is not
monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_two_two_two :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 2 2 r 2) := by
  intro hmono
  have hle := hmono (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_two_two_two_one_lt_half) hle

/-- The upper threshold strictly increases from `1` to `2`, so it is not
antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_two_two_two :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 2 2 r 2) := by
  intro hanti
  have hle := hanti (show (1 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_two_two_two_one_lt_two) hle

/-- The lower threshold strictly increases from `1/2` to `1`, so it is not
antitone in the discount on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_two_two_two :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 2 2 r 2) := by
  intro hanti
  have hle := hanti (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  exact (not_le_of_gt stockOwnFoldLowerStrengthThreshold_two_two_two_half_lt_one) hle

/-- The lower threshold strictly decreases from `1` to `2`, so it is not
monotone in the discount on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_two_two_two :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 2 2 r 2) := by
  intro hmono
  have hle := hmono (show (1 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt stockOwnFoldLowerStrengthThreshold_two_two_two_two_lt_one) hle

/-- On positive discounts, strict comparison of the loss ratios is exactly
the displayed polynomial sign condition. -/
theorem stockOwnLossRatio_two_two_two_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnLossRatio 2 2 r₁ 2 < stockOwnLossRatio 2 2 r₂ 2 ↔
      (r₁ - r₂) * (15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8) < 0 := by
  rw [stockOwnLossRatio_two_two_two, stockOwnLossRatio_two_two_two,
    div_lt_div_iff₀ (zetaTwoTwoTwoLossRatioDenom_pos hr₁)
      (zetaTwoTwoTwoLossRatioDenom_pos hr₂)]
  have hfac :
      (5 * r₁ ^ 2 + 2 * r₁ + 2) * (10 * r₂ ^ 2 + 10 * r₂ + 2) -
        (5 * r₂ ^ 2 + 2 * r₂ + 2) * (10 * r₁ ^ 2 + 10 * r₁ + 2) =
        2 * (r₁ - r₂) * (15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8) := by ring
  constructor <;> intro h <;> nlinarith [hfac]

/-- Corrected upper-threshold comparison law on this slice: no hypothesis
relating `stockLossC` and `stockLossS` is needed. -/
theorem stockOwnFoldStrengthThreshold_two_two_two_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 2 2 r₁ 2 <
        stockOwnFoldStrengthThreshold 2 2 r₂ 2 ↔
      (r₁ - r₂) * (15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8) < 0 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 2) (γr₁ := r₁) (γr₂ := r₂) (η := 2)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_two_two_lt_iff r₁ r₂ hr₁ hr₂

/-- Corrected lower-threshold comparison law on this slice, with the
opposite polynomial sign from the upper threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_two_two_two_lt_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 2 2 r₁ 2 <
        stockOwnFoldLowerStrengthThreshold 2 2 r₂ 2 ↔
      0 < (r₁ - r₂) * (15 * r₁ * r₂ - 5 * r₁ - 5 * r₂ - 8) := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 2) (γr₁ := r₁) (γr₂ := r₂) (η := 2)
    (by norm_num) (by norm_num) hr₁ hr₂]
  rw [stockOwnLossRatio_two_two_two_lt_iff r₂ r₁ hr₂ hr₁]
  constructor <;> intro h <;> nlinarith

/-! ## Corrected conditional discriminant laws -/

/-- Above `log 2`, positive discriminant is equivalent to lying strictly above
the upper threshold at every positive discount on this slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_two_two_two
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 2 2 r 2 β ↔
      stockOwnFoldStrengthThreshold 2 2 r 2 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 2) (ζ := 2) (γr := r) (η := 2)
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
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_two_two_two
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 2 2 r 2 β ↔
      β < stockOwnFoldLowerStrengthThreshold 2 2 r 2 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 2) (ζ := 2) (γr := r) (η := 2)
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
theorem stockOwnFoldDiscriminant_neg_iff_upper_of_log_two_lt_two_two_two
    {r β : ℝ} (hr : 0 < r) (hβ : Real.log 2 < β) :
    stockOwnFoldDiscriminant 2 2 r 2 β < 0 ↔
      β < stockOwnFoldStrengthThreshold 2 2 r 2 := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 2) (ζ := 2) (γr := r) (η := 2)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨_, hupper⟩
    exact hupper
  · intro hupper
    exact ⟨hlow.trans hβ, hupper⟩

/-- Below `log 2`, negative discriminant is equivalent to lying strictly above
the lower threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_lower_of_lt_log_two_two_two_two
    {r β : ℝ} (hr : 0 < r) (hβ : β < Real.log 2) :
    stockOwnFoldDiscriminant 2 2 r 2 β < 0 ↔
      stockOwnFoldLowerStrengthThreshold 2 2 r 2 < β := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 2) (ζ := 2) (γr := r) (η := 2)
    (by norm_num) (by norm_num) hr
  rw [stockOwnFoldDiscriminant_neg_iff (by norm_num) (by norm_num) hr β]
  constructor
  · rintro ⟨hlow, _⟩
    exact hlow
  · intro hlow
    exact ⟨hlow, hβ.trans hup⟩

end SafeAgents.StockChain.OwnFixedPoint.ZetaTwoTwoTwoConditionalCounterexamples

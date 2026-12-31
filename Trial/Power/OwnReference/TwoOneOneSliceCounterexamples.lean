import Trial.Power.OwnReference.FreshFoldConditionalCounterexamples

/-!
# Fresh rational fold-threshold counterexamples on the slice `(2, 1, η = 1)`

This file studies the fresh rational slice `(γh, ζ, η) = (2, 1, 1)` of the
own-reference fold thresholds, distinct from the merged slices `(3, 1, 2)` and
`(3, 1, 3)`.  The pure-loss constants are `S = 1 / 3` and `c = 1 / 2`, so the
hypothesis `stockLossC ≤ stockLossS` of the conditional comparison law fails.

The pure-loss ratio is

`(3 * γr ^ 2 + 2 * γr + 2) / (6 * γr ^ 2 + 6 * γr + 2)`.

Its fibers have an exact algebraic description: for real `r₁`, `r₂`, the two
ratios agree exactly when `r₁ = r₂` or `(r₁ - 1) (r₂ - 1) = 7 / 3`.  In
particular the distinct positive discounts `2` and `10 / 3` share the ratio
`9 / 19`, hence both fold thresholds agree there; while `1` has ratio `1 / 2`
and `10` has ratio `161 / 331`, so the thresholds are monotone in neither
direction in `γr`.  The ratio has its unique minimum on `(0, ∞)` at
`1 + sqrt 21 / 3`, with value `2 - sqrt 21 / 3`, and the upper threshold has
the corresponding exact monotonicity intervals.  Exact radical threshold
values at `γr = 1` are `log 2 * (3 ± 2 sqrt 2)`.  Finally we record rational
discriminant witnesses and the corrected conditional discriminant laws that
survive without any condition on the two losses.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TwoOneOneConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

/-! ## Exact loss formulas on the slice `(2, 1, 1)` -/

lemma stockLossC_one_one : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_two_one_one : stockLossS 2 1 1 = 1 / 3 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- On the fresh slice `(2, 1, 1)` the hypothesis `stockLossC ≤ stockLossS`
of the merged conditional comparison law fails. -/
theorem not_stockLossC_le_stockLossS_two_one_one :
    ¬ stockLossC 1 1 ≤ stockLossS 2 1 1 := by
  rw [stockLossC_one_one, stockLossS_two_one_one]
  norm_num

theorem stockHoldLoss_two_one_one (r : ℝ) :
    stockHoldLoss 2 1 r 1 = (3 * r ^ 2 + 2 * r + 2) / 6 := by
  rw [stockHoldLoss_eq_formula, stockLossS_two_one_one,
    stockLossC_one_one]
  ring

theorem stockUseLoss_two_one_one (r : ℝ) :
    stockUseLoss 2 1 r 1 = (6 * r ^ 2 + 6 * r + 2) / 6 := by
  rw [stockUseLoss_eq_formula, stockLossS_two_one_one]
  ring

theorem stockOwnLossRatio_two_one_one (r : ℝ) :
    stockOwnLossRatio 2 1 r 1 =
      (3 * r ^ 2 + 2 * r + 2) / (6 * r ^ 2 + 6 * r + 2) := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_two_one_one, stockUseLoss_two_one_one]
  exact div_div_div_cancel_right₀ (by norm_num : (6 : ℝ) ≠ 0) _ _

/-- The denominator of the loss-ratio formula is positive at every real
discount. -/
lemma twoOneOneLossRatioDenom_pos (r : ℝ) :
    0 < 6 * r ^ 2 + 6 * r + 2 := by
  have h : 0 ≤ (r + 1 / 2) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Exact description of equal loss ratios and equal thresholds -/

/-- Two real discounts on the fresh slice `(2, 1, 1)` have the same pure-loss
ratio exactly when they coincide or satisfy `(r₁ - 1) (r₂ - 1) = 7 / 3`. -/
theorem stockOwnLossRatio_two_one_one_eq_iff (r₁ r₂ : ℝ) :
    stockOwnLossRatio 2 1 r₁ 1 = stockOwnLossRatio 2 1 r₂ 1 ↔
      r₁ = r₂ ∨ (r₁ - 1) * (r₂ - 1) = 7 / 3 := by
  rw [stockOwnLossRatio_two_one_one, stockOwnLossRatio_two_one_one,
    div_eq_div_iff (ne_of_gt (twoOneOneLossRatioDenom_pos r₁))
      (ne_of_gt (twoOneOneLossRatioDenom_pos r₂))]
  have hfac :
      (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) -
        (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) =
        2 * (r₁ - r₂) * (3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4) := by ring
  constructor
  · intro h
    have hsub :
        (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) -
          (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) = 0 := by
      linarith
    rw [hfac] at hsub
    rcases mul_eq_zero.mp hsub with htwo | hres
    · left
      linarith
    · right
      nlinarith
  · intro h
    rw [← sub_eq_zero, hfac]
    rcases h with rfl | h
    · ring
    · have hres : 3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4 = 0 := by
        nlinarith
      rw [hres]
      ring

/-- Equality of the upper fold thresholds on the slice is exactly the same
fiber relation on the two discounts. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldStrengthThreshold 2 1 r₁ 1 =
        stockOwnFoldStrengthThreshold 2 1 r₂ 1 ↔
      r₁ = r₂ ∨ (r₁ - 1) * (r₂ - 1) = 7 / 3 := by
  rw [stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 1)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_one_one_eq_iff r₁ r₂

/-- Equality of the lower fold thresholds on the slice is the same fiber
relation. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_eq_iff (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1 =
        stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1 ↔
      r₁ = r₂ ∨ (r₁ - 1) * (r₂ - 1) = 7 / 3 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 1)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_one_one_eq_iff r₁ r₂

/-- For real `r ≠ 1`, the partner `1 + 7 / (3 (r - 1))` has the same
pure-loss ratio. -/
theorem stockOwnLossRatio_two_one_one_partner {r : ℝ} (hr : r ≠ 1) :
    stockOwnLossRatio 2 1 (1 + 7 / (3 * (r - 1))) 1 =
      stockOwnLossRatio 2 1 r 1 := by
  apply (stockOwnLossRatio_two_one_one_eq_iff _ _).2
  right
  field_simp [sub_ne_zero.mpr hr]
  ring

/-- Distinct positive discounts with the same pure-loss ratio must both
exceed `1`. -/
theorem stockOwnLossRatio_two_one_one_eq_of_pos {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (heq : stockOwnLossRatio 2 1 r₁ 1 = stockOwnLossRatio 2 1 r₂ 1) :
    1 < r₁ ∧ 1 < r₂ := by
  have hrel : (r₁ - 1) * (r₂ - 1) = 7 / 3 := by
    rcases (stockOwnLossRatio_two_one_one_eq_iff r₁ r₂).1 heq with h | h
    · exact absurd h hne
    · exact h
  have hpos : 0 < (r₁ - 1) * (r₂ - 1) := by rw [hrel]; norm_num
  have hsame : (0 < r₁ - 1 ∧ 0 < r₂ - 1) ∨ (r₁ - 1 < 0 ∧ r₂ - 1 < 0) := by
    rcases lt_trichotomy (r₁ - 1) 0 with h₁' | h₁' | h₁'
    · right
      have h₂' : r₂ - 1 < 0 := by
        by_contra hnot
        have hnonneg : 0 ≤ r₂ - 1 := le_of_not_gt hnot
        have : (r₁ - 1) * (r₂ - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt h₁') hnonneg
        linarith
      exact ⟨h₁', h₂'⟩
    · exfalso
      rw [h₁'] at hpos
      simp at hpos
    · left
      have h₂' : 0 < r₂ - 1 := by
        by_contra hnot
        have hnonpos : r₂ - 1 ≤ 0 := le_of_not_gt hnot
        have : (r₁ - 1) * (r₂ - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt h₁') hnonpos
        linarith
      exact ⟨h₁', h₂'⟩
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor <;> linarith
  · exfalso
    have hlt1 : r₁ < 1 := by linarith
    have hlt2 : r₂ < 1 := by linarith
    have hprod_lt : (r₁ - 1) * (r₂ - 1) = (1 - r₁) * (1 - r₂) := by ring
    have hprod_lt_two : (1 - r₁) * (1 - r₂) < 1 := by
      have ha : 0 < 1 - r₁ := by linarith
      have hb : 0 < 1 - r₂ := by linarith
      have ha1 : 1 - r₁ < 1 := by linarith
      have hb1 : 1 - r₂ < 1 := by linarith
      nlinarith [mul_pos ha hb]
    rw [hprod_lt] at hrel
    linarith

/-! ## Exact rational values and order comparisons on the slice -/

lemma stockOwnLossRatio_two_one_one_one :
    stockOwnLossRatio 2 1 1 1 = 1 / 2 := by
  rw [stockOwnLossRatio_two_one_one]
  norm_num

lemma stockOwnLossRatio_two_one_one_half :
    stockOwnLossRatio 2 1 (1 / 2) 1 = 15 / 26 := by
  rw [stockOwnLossRatio_two_one_one]
  norm_num

lemma stockOwnLossRatio_two_one_one_two :
    stockOwnLossRatio 2 1 2 1 = 9 / 19 := by
  rw [stockOwnLossRatio_two_one_one]
  norm_num

lemma stockOwnLossRatio_two_one_one_ten_thirds :
    stockOwnLossRatio 2 1 (10 / 3) 1 = 9 / 19 := by
  rw [stockOwnLossRatio_two_one_one]
  norm_num

lemma stockOwnLossRatio_two_one_one_ten :
    stockOwnLossRatio 2 1 10 1 = 161 / 331 := by
  rw [stockOwnLossRatio_two_one_one]
  norm_num

theorem stockOwnLossRatio_two_one_one_two_lt_one :
    stockOwnLossRatio 2 1 2 1 < stockOwnLossRatio 2 1 1 1 := by
  rw [stockOwnLossRatio_two_one_one_two, stockOwnLossRatio_two_one_one_one]
  norm_num

theorem stockOwnLossRatio_two_one_one_two_lt_ten :
    stockOwnLossRatio 2 1 2 1 < stockOwnLossRatio 2 1 10 1 := by
  rw [stockOwnLossRatio_two_one_one_two, stockOwnLossRatio_two_one_one_ten]
  norm_num

theorem stockOwnLossRatio_two_one_one_one_lt_half :
    stockOwnLossRatio 2 1 1 1 < stockOwnLossRatio 2 1 (1 / 2) 1 := by
  rw [stockOwnLossRatio_two_one_one_one, stockOwnLossRatio_two_one_one_half]
  norm_num

/-- The distinct positive discounts `2` and `10 / 3` have the same upper
fold threshold on the fresh slice. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_two_eq_ten_thirds :
    stockOwnFoldStrengthThreshold 2 1 2 1 =
      stockOwnFoldStrengthThreshold 2 1 (10 / 3) 1 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 1) (γr₁ := 2) (γr₂ := (10 / 3 : ℝ)) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_two_one_one_two,
    stockOwnLossRatio_two_one_one_ten_thirds]

/-- The distinct positive discounts `2` and `10 / 3` also have the same
lower fold threshold on the fresh slice. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_two_eq_ten_thirds :
    stockOwnFoldLowerStrengthThreshold 2 1 2 1 =
      stockOwnFoldLowerStrengthThreshold 2 1 (10 / 3) 1 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (γh := 2) (ζ := 1) (γr₁ := 2) (γr₂ := (10 / 3 : ℝ)) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_two_one_one_two,
    stockOwnLossRatio_two_one_one_ten_thirds]

theorem stockOwnFoldStrengthThreshold_two_one_one_two_lt_one :
    stockOwnFoldStrengthThreshold 2 1 2 1 <
      stockOwnFoldStrengthThreshold 2 1 1 1 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 1) (γr₁ := 2) (γr₂ := 1) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_one_one_two_lt_one

theorem stockOwnFoldStrengthThreshold_two_one_one_two_lt_ten :
    stockOwnFoldStrengthThreshold 2 1 2 1 <
      stockOwnFoldStrengthThreshold 2 1 10 1 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 1) (γr₁ := 2) (γr₂ := 10) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_one_one_two_lt_ten

theorem stockOwnFoldLowerStrengthThreshold_two_one_one_one_lt_two :
    stockOwnFoldLowerStrengthThreshold 2 1 1 1 <
      stockOwnFoldLowerStrengthThreshold 2 1 2 1 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 1) (γr₁ := 1) (γr₂ := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_one_one_two_lt_one

theorem stockOwnFoldLowerStrengthThreshold_two_one_one_ten_lt_two :
    stockOwnFoldLowerStrengthThreshold 2 1 10 1 <
      stockOwnFoldLowerStrengthThreshold 2 1 2 1 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 1) (γr₁ := 10) (γr₂ := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact stockOwnLossRatio_two_one_one_two_lt_ten

/-! ## Counterexamples to unconditional equality and monotonicity laws -/

/-- Equality of upper thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldStrengthThreshold 2 1 r₁ 1 =
        stockOwnFoldStrengthThreshold 2 1 r₂ 1 ↔ r₁ = r₂)) := by
  intro h
  have heq : (2 : ℝ) = 10 / 3 :=
    (h 2 (10 / 3) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_two_one_one_two_eq_ten_thirds
  norm_num at heq

/-- Equality of lower thresholds does not imply equality of the discounts. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      (stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1 =
        stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1 ↔ r₁ = r₂)) := by
  intro h
  have heq : (2 : ℝ) = 10 / 3 :=
    (h 2 (10 / 3) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_two_one_one_two_eq_ten_thirds
  norm_num at heq

/-- The equal upper thresholds at `2 < 10 / 3` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 2 1 r₂ 1 <
        stockOwnFoldStrengthThreshold 2 1 r₁ 1) := by
  intro h
  have hlt := h 2 (10 / 3) (by norm_num) (by norm_num)
  rw [← stockOwnFoldStrengthThreshold_two_one_one_two_eq_ten_thirds] at hlt
  exact (lt_irrefl _ hlt)

/-- The equal upper thresholds at `2 < 10 / 3` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictMono_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldStrengthThreshold 2 1 r₁ 1 <
        stockOwnFoldStrengthThreshold 2 1 r₂ 1) := by
  intro h
  have hlt := h 2 (10 / 3) (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_two_one_one_two_eq_ten_thirds] at hlt
  exact (lt_irrefl _ hlt)

/-- The equal lower thresholds at `2 < 10 / 3` refute strict antitonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictAnti_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1 <
        stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1) := by
  intro h
  have hlt := h 2 (10 / 3) (by norm_num) (by norm_num)
  rw [← stockOwnFoldLowerStrengthThreshold_two_one_one_two_eq_ten_thirds] at hlt
  exact (lt_irrefl _ hlt)

/-- The equal lower thresholds at `2 < 10 / 3` refute strict monotonicity. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_strictMono_gammaR_two_one_one :
    ¬ (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1 <
        stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1) := by
  intro h
  have hlt := h 2 (10 / 3) (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_two_one_one_two_eq_ten_thirds] at hlt
  exact (lt_irrefl _ hlt)

/-- The upper threshold strictly decreases from `1` to `2`, so it is not
monotone in `γr` on this slice. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_two_one_one :
    ¬ Monotone (fun r : ℝ => stockOwnFoldStrengthThreshold 2 1 r 1) := by
  intro hmono
  have hle := hmono (show (1 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_two_one_one_two_lt_one) hle

/-- The upper threshold strictly increases from `2` to `10`, so it is not
antitone in `γr` on this slice. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_two_one_one :
    ¬ Antitone (fun r : ℝ => stockOwnFoldStrengthThreshold 2 1 r 1) := by
  intro hanti
  have hle := hanti (show (2 : ℝ) ≤ 10 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_two_one_one_two_lt_ten) hle

/-- The lower threshold strictly increases from `1` to `2`, so it is not
antitone in `γr` on this slice. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_two_one_one :
    ¬ Antitone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 2 1 r 1) := by
  intro hanti
  have hle := hanti (show (1 : ℝ) ≤ 2 by norm_num)
  exact (not_le_of_gt stockOwnFoldLowerStrengthThreshold_two_one_one_one_lt_two) hle

/-- The lower threshold strictly decreases from `2` to `10`, so it is not
monotone in `γr` on this slice. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_two_one_one :
    ¬ Monotone (fun r : ℝ => stockOwnFoldLowerStrengthThreshold 2 1 r 1) := by
  intro hmono
  have hle := hmono (show (2 : ℝ) ≤ 10 by norm_num)
  exact (not_le_of_gt stockOwnFoldLowerStrengthThreshold_two_one_one_ten_lt_two) hle

/-! ## Exact radical threshold values at `γr = 1` -/

lemma sqrt_one_half : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem stockOwnFoldStrengthThreshold_two_one_one_one_value :
    stockOwnFoldStrengthThreshold 2 1 1 1 =
      Real.log 2 * (3 + 2 * Real.sqrt 2) := by
  have hH : 0 ≤ stockHoldLoss 2 1 1 1 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 2 1 1 1 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_two_one_one_one]
  have hs : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : (1 : ℝ) - Real.sqrt 2 / 2 ≠ 0 := by linarith
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : (1 + Real.sqrt (1 / 2 : ℝ)) / (1 - Real.sqrt (1 / 2)) =
      3 + 2 * Real.sqrt 2 := by
    rw [sqrt_one_half]
    field_simp [hden]
    nlinarith [h2]
  calc
    Real.log 2 * (1 + Real.sqrt (1 / 2)) / (1 - Real.sqrt (1 / 2)) =
        Real.log 2 * ((1 + Real.sqrt (1 / 2)) / (1 - Real.sqrt (1 / 2))) := by ring
    _ = Real.log 2 * (3 + 2 * Real.sqrt 2) := by rw [hfac]

theorem stockOwnFoldLowerStrengthThreshold_two_one_one_one_value :
    stockOwnFoldLowerStrengthThreshold 2 1 1 1 =
      Real.log 2 * (3 - 2 * Real.sqrt 2) := by
  have hH : 0 ≤ stockHoldLoss 2 1 1 1 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 2 1 1 1 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_two_one_one_one]
  have hden : (1 : ℝ) + Real.sqrt 2 / 2 ≠ 0 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : (1 - Real.sqrt (1 / 2 : ℝ)) / (1 + Real.sqrt (1 / 2)) =
      3 - 2 * Real.sqrt 2 := by
    rw [sqrt_one_half]
    field_simp [hden]
    nlinarith [h2]
  calc
    Real.log 2 * (1 - Real.sqrt (1 / 2)) / (1 + Real.sqrt (1 / 2)) =
        Real.log 2 * ((1 - Real.sqrt (1 / 2)) / (1 + Real.sqrt (1 / 2))) := by ring
    _ = Real.log 2 * (3 - 2 * Real.sqrt 2) := by rw [hfac]

/-! ## Corrected conditional discriminant laws (no condition on the losses) -/

/-- Above `log 2`, positive discriminant is equivalent to being strictly
above the upper fold threshold.  No hypothesis on `stockLossC` and
`stockLossS` is needed. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt
    {γh ζ γr η β : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant γh ζ γr η β ↔
      stockOwnFoldStrengthThreshold γh ζ γr η < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two hγh hθ hγr
  rw [stockOwnFoldDiscriminant_pos_iff hγh hθ hγr β]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt_of_ge (le_of_lt (hlow.trans hβ)))
    · exact h
  · intro h
    exact Or.inr h

/-- Below `log 2`, positive discriminant is equivalent to being strictly
below the lower fold threshold. -/
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two
    {γh ζ γr η β : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant γh ζ γr η β ↔
      β < stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold hγh hθ hγr
  rw [stockOwnFoldDiscriminant_pos_iff hγh hθ hγr β]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt_of_ge (le_of_lt (hβ.trans hup)))
  · intro h
    exact Or.inl h

/-- Above `log 2`, negative discriminant is equivalent to being strictly
below the upper fold threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_upper_of_log_two_lt
    {γh ζ γr η β : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (hβ : Real.log 2 < β) :
    stockOwnFoldDiscriminant γh ζ γr η β < 0 ↔
      β < stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two hγh hθ hγr
  rw [stockOwnFoldDiscriminant_neg_iff hγh hθ hγr β]
  constructor
  · rintro ⟨_, hupper⟩
    exact hupper
  · intro hupper
    exact ⟨hlow.trans hβ, hupper⟩

/-- Below `log 2`, negative discriminant is equivalent to being strictly
above the lower fold threshold. -/
theorem stockOwnFoldDiscriminant_neg_iff_lower_of_lt_log_two
    {γh ζ γr η β : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 < γr) (hβ : β < Real.log 2) :
    stockOwnFoldDiscriminant γh ζ γr η β < 0 ↔
      stockOwnFoldLowerStrengthThreshold γh ζ γr η < β := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold hγh hθ hγr
  rw [stockOwnFoldDiscriminant_neg_iff hγh hθ hγr β]
  constructor
  · rintro ⟨hlow, _⟩
    exact hlow
  · intro hlow
    exact ⟨hlow, hβ.trans hup⟩

/-! ## Rational discriminant witnesses at `γr = 1` and refuted implications -/

/-- At `γr = 1`, the lower threshold is strictly above `1 / 10`. -/
theorem one_tenth_lt_stockOwnFoldLowerStrengthThreshold_two_one_one_one :
    (1 / 10 : ℝ) < stockOwnFoldLowerStrengthThreshold 2 1 1 1 := by
  rw [stockOwnFoldLowerStrengthThreshold_two_one_one_one_value]
  have hs : Real.sqrt 2 < 17 / 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfactor : (1 / 6 : ℝ) < 3 - 2 * Real.sqrt 2 := by linarith
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (1 / 10 : ℝ) < (693 / 1000) * (1 / 6) := by norm_num
    _ < Real.log 2 * (1 / 6) :=
      mul_lt_mul_of_pos_right hlog (by norm_num)
    _ < Real.log 2 * (3 - 2 * Real.sqrt 2) :=
      mul_lt_mul_of_pos_left hfactor hlogpos

/-- At `γr = 1`, the upper threshold is strictly above `1`. -/
theorem one_lt_stockOwnFoldStrengthThreshold_two_one_one_one :
    (1 : ℝ) < stockOwnFoldStrengthThreshold 2 1 1 1 := by
  rw [stockOwnFoldStrengthThreshold_two_one_one_one_value]
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfactor : (3 : ℝ) < 3 + 2 * Real.sqrt 2 := by linarith
  calc
    (1 : ℝ) < (693 / 1000) * 3 := by norm_num
    _ < Real.log 2 * 3 := mul_lt_mul_of_pos_right hlog (by norm_num)
    _ < Real.log 2 * (3 + 2 * Real.sqrt 2) :=
      mul_lt_mul_of_pos_left hfactor hlogpos

/-- Positive discriminant below `log 2`: the rational strength `1 / 10`
lies below the lower threshold. -/
theorem stockOwnFoldDiscriminant_pos_two_one_one_one_tenth :
    0 < stockOwnFoldDiscriminant 2 1 1 1 (1 / 10) := by
  apply (stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) (1 / 10)).2
  exact Or.inl one_tenth_lt_stockOwnFoldLowerStrengthThreshold_two_one_one_one

/-- Negative discriminant above `log 2`: the rational strength `1` lies
strictly between the two thresholds. -/
theorem stockOwnFoldDiscriminant_neg_two_one_one_one_one :
    stockOwnFoldDiscriminant 2 1 1 1 1 < 0 := by
  apply (stockOwnFoldDiscriminant_neg_iff
    (by norm_num) (by norm_num) (by norm_num) 1).2
  constructor
  · have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
      (γh := 2) (ζ := 1) (γr := (1 : ℝ)) (η := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have hlog : Real.log 2 < (1 : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith
  · exact one_lt_stockOwnFoldStrengthThreshold_two_one_one_one

/-- Positive discriminant and positive strength do not unconditionally imply
`log 2 < β`. -/
theorem not_discriminant_pos_imp_log_two_lt_two_one_one_one :
    ¬ (∀ β : ℝ, 0 < β →
      0 < stockOwnFoldDiscriminant 2 1 1 1 β → Real.log 2 < β) := by
  intro h
  have hβ := h (1 / 10) (by norm_num)
    stockOwnFoldDiscriminant_pos_two_one_one_one_tenth
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- `log 2 < β` does not unconditionally imply nonnegative discriminant. -/
theorem not_log_two_lt_imp_discriminant_nonneg_two_one_one_one :
    ¬ (∀ β : ℝ, Real.log 2 < β →
      0 ≤ stockOwnFoldDiscriminant 2 1 1 1 β) := by
  intro h
  have hnn := h 1 (by linarith [Real.log_two_lt_d9])
  have hneg := stockOwnFoldDiscriminant_neg_two_one_one_one_one
  linarith

/-- Instantiated corrected law above `log 2` on the fresh slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_two_one_one_one
    {β : ℝ} (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 2 1 1 1 β ↔
      stockOwnFoldStrengthThreshold 2 1 1 1 < β :=
  stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt
    (γh := 2) (ζ := 1) (γr := 1) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) hβ

/-- Instantiated corrected law below `log 2` on the fresh slice. -/
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_two_one_one_one
    {β : ℝ} (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 2 1 1 1 β ↔
      β < stockOwnFoldLowerStrengthThreshold 2 1 1 1 :=
  stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two
    (γh := 2) (ζ := 1) (γr := 1) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) hβ

/-! ## Unique minimum of the loss ratio and monotonicity intervals -/

/-- The positive critical discount at which the pure-loss ratio on the slice
`(2, 1, 1)` attains its minimum. -/
noncomputable def twoOneOneCritical : ℝ := 1 + Real.sqrt 21 / 3

lemma three_lt_sqrt_twenty_one : (3 : ℝ) < Real.sqrt 21 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma one_lt_twoOneOneCritical : 1 < twoOneOneCritical := by
  unfold twoOneOneCritical
  have hs : 0 < Real.sqrt 21 / 3 := by positivity
  linarith

lemma two_lt_twoOneOneCritical : 2 < twoOneOneCritical := by
  unfold twoOneOneCritical
  have hs := three_lt_sqrt_twenty_one
  linarith

lemma twoOneOneCritical_root :
    3 * twoOneOneCritical ^ 2 - 6 * twoOneOneCritical - 4 = 0 := by
  unfold twoOneOneCritical
  have hsq : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- On `(0, twoOneOneCritical)`, the mixed term `3 r₁ r₂ - 3 r₁ - 3 r₂ - 4`
is negative for `r₁ < r₂`. -/
lemma three_mul_mul_sub_neg_of_lt_of_le_critical {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂c : r₂ ≤ twoOneOneCritical) :
    3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4 < 0 := by
  set c := twoOneOneCritical with hcdef
  have hc1 : 1 < c := one_lt_twoOneOneCritical
  have hc2 : 2 < c := by rw [hcdef]; exact two_lt_twoOneOneCritical
  have hroot : 3 * c ^ 2 - 6 * c - 4 = 0 := twoOneOneCritical_root
  have ha : 0 < c - r₁ := by linarith
  have hb : 0 ≤ c - r₂ := by linarith
  have hc_lt : c - r₁ < c := by linarith
  have hlt_ca : c - r₂ < (c - 1) * (c - r₁) := by
    have hstep : 1 * (c - r₁) < (c - 1) * (c - r₁) :=
      mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < c - 1) ha
    rw [one_mul] at hstep
    linarith
  have hab_le : (c - r₁) * (c - r₂) ≤ c * (c - r₂) :=
    mul_le_mul_of_nonneg_right (le_of_lt hc_lt) hb
  have hcb_lt : c * (c - r₂) < (c - 1) * ((c - r₁) + (c - r₂)) := by
    have hdiff : (c - 1) * ((c - r₁) + (c - r₂)) - c * (c - r₂) =
        (c - 1) * (c - r₁) - (c - r₂) := by ring
    linarith
  have hprod_lt : (c - r₁) * (c - r₂) <
      (c - 1) * ((c - r₁) + (c - r₂)) := lt_of_le_of_lt hab_le hcb_lt
  have hg : 3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4 =
      3 * (c - r₁) * (c - r₂) -
        3 * (c - 1) * ((c - r₁) + (c - r₂)) := by
    have hdiff :
        (3 * (c - r₁) * (c - r₂) -
            3 * (c - 1) * ((c - r₁) + (c - r₂))) -
          (3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4) =
        -(3 * c ^ 2 - 6 * c - 4) := by ring
    rw [hroot] at hdiff
    linarith
  rw [hg]
  nlinarith

/-- On `[twoOneOneCritical, ∞)`, the mixed term `3 r₁ r₂ - 3 r₁ - 3 r₂ - 4`
is positive for `r₁ < r₂`. -/
lemma three_mul_mul_sub_pos_of_critical_le {r₁ r₂ : ℝ}
    (hc : twoOneOneCritical ≤ r₁) (h₁₂ : r₁ < r₂) :
    0 < 3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4 := by
  set c := twoOneOneCritical with hcdef
  have hc1 : 1 < c := one_lt_twoOneOneCritical
  have hroot : 3 * c ^ 2 - 6 * c - 4 = 0 := twoOneOneCritical_root
  have ha : 0 ≤ r₁ - c := by linarith
  have hb : 0 < r₂ - c := by linarith
  have hsum : 0 < (r₁ - c) + (r₂ - c) := by linarith
  have hpos₁ : 0 < 3 * (c - 1) * ((r₁ - c) + (r₂ - c)) := by
    have hc1' : 0 < c - 1 := by linarith
    positivity
  have hpos₂ : 0 ≤ 3 * (r₁ - c) * (r₂ - c) := by positivity
  have hg : 3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4 =
      3 * (c - 1) * ((r₁ - c) + (r₂ - c)) +
        3 * (r₁ - c) * (r₂ - c) := by
    have hdiff :
        (3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4) -
          (3 * (c - 1) * ((r₁ - c) + (r₂ - c)) +
            3 * (r₁ - c) * (r₂ - c)) =
        3 * c ^ 2 - 6 * c - 4 := by ring
    rw [hroot] at hdiff
    linarith
  rw [hg]
  linarith

/-- The pure-loss ratio is strictly decreasing on `(0, twoOneOneCritical]`. -/
theorem stockOwnLossRatio_two_one_one_lt_of_lt_of_le_critical {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h₁₂ : r₁ < r₂) (hr₂c : r₂ ≤ twoOneOneCritical) :
    stockOwnLossRatio 2 1 r₂ 1 < stockOwnLossRatio 2 1 r₁ 1 := by
  rw [stockOwnLossRatio_two_one_one, stockOwnLossRatio_two_one_one,
    div_lt_div_iff₀ (twoOneOneLossRatioDenom_pos r₂)
      (twoOneOneLossRatioDenom_pos r₁)]
  have hg := three_mul_mul_sub_neg_of_lt_of_le_critical hr₁ h₁₂ hr₂c
  have hpos : 0 < 2 * (r₂ - r₁) := by
    have : 0 < r₂ - r₁ := sub_pos.mpr h₁₂
    positivity
  have hfac :
      (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) -
        (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) =
        2 * (r₂ - r₁) * (3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4) := by ring
  have hneg : (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) -
      (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg hpos hg
  linarith

/-- The pure-loss ratio is strictly increasing on
`[twoOneOneCritical, ∞)`. -/
theorem stockOwnLossRatio_two_one_one_lt_of_critical_le {r₁ r₂ : ℝ}
    (hc : twoOneOneCritical ≤ r₁) (h₁₂ : r₁ < r₂) :
    stockOwnLossRatio 2 1 r₁ 1 < stockOwnLossRatio 2 1 r₂ 1 := by
  rw [stockOwnLossRatio_two_one_one, stockOwnLossRatio_two_one_one,
    div_lt_div_iff₀ (twoOneOneLossRatioDenom_pos r₁)
      (twoOneOneLossRatioDenom_pos r₂)]
  have hg := three_mul_mul_sub_pos_of_critical_le hc h₁₂
  have hpos : 0 < 2 * (r₂ - r₁) := by
    have : 0 < r₂ - r₁ := sub_pos.mpr h₁₂
    positivity
  have hfac :
      (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) -
        (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) =
        2 * (r₂ - r₁) * (3 * r₁ * r₂ - 3 * r₁ - 3 * r₂ - 4) := by ring
  have hposdiff :
      0 < (3 * r₂ ^ 2 + 2 * r₂ + 2) * (6 * r₁ ^ 2 + 6 * r₁ + 2) -
        (3 * r₁ ^ 2 + 2 * r₁ + 2) * (6 * r₂ ^ 2 + 6 * r₂ + 2) := by
    rw [hfac]
    exact mul_pos hpos hg
  linarith

/-- The exact minimum value of the pure-loss ratio on the slice is
`2 - sqrt 21 / 3`. -/
theorem stockOwnLossRatio_two_one_one_critical_value :
    stockOwnLossRatio 2 1 twoOneOneCritical 1 =
      2 - Real.sqrt 21 / 3 := by
  rw [stockOwnLossRatio_two_one_one]
  have hroot := twoOneOneCritical_root
  have hval : 2 - Real.sqrt 21 / 3 = 3 - twoOneOneCritical := by
    unfold twoOneOneCritical
    ring
  rw [hval]
  rw [div_eq_iff (ne_of_gt (twoOneOneLossRatioDenom_pos twoOneOneCritical))]
  have hdiff :
      (3 * twoOneOneCritical ^ 2 + 2 * twoOneOneCritical + 2) -
        (3 - twoOneOneCritical) *
          (6 * twoOneOneCritical ^ 2 + 6 * twoOneOneCritical + 2) =
      (2 * twoOneOneCritical + 1) *
        (3 * twoOneOneCritical ^ 2 - 6 * twoOneOneCritical - 4) := by ring
  rw [← sub_eq_zero, hdiff, hroot, mul_zero]

/-- The critical value is a global minimum of the pure-loss ratio over all
positive discounts. -/
theorem stockOwnLossRatio_two_one_one_critical_le {r : ℝ} (hr : 0 < r) :
    stockOwnLossRatio 2 1 twoOneOneCritical 1 ≤
      stockOwnLossRatio 2 1 r 1 := by
  rcases lt_trichotomy r twoOneOneCritical with hlt | heq | hgt
  · exact (stockOwnLossRatio_two_one_one_lt_of_lt_of_le_critical
      hr hlt le_rfl).le
  · rw [heq]
  · exact (stockOwnLossRatio_two_one_one_lt_of_critical_le
      le_rfl hgt).le

/-- Strict global minimality away from the critical discount. -/
theorem stockOwnLossRatio_two_one_one_critical_lt_of_ne {r : ℝ}
    (hr : 0 < r) (hne : r ≠ twoOneOneCritical) :
    stockOwnLossRatio 2 1 twoOneOneCritical 1 <
      stockOwnLossRatio 2 1 r 1 := by
  rcases lt_or_gt_of_ne hne with hrc | hcr
  · exact stockOwnLossRatio_two_one_one_lt_of_lt_of_le_critical
      hr hrc le_rfl
  · exact stockOwnLossRatio_two_one_one_lt_of_critical_le le_rfl hcr

lemma zero_lt_twoOneOneCritical : 0 < twoOneOneCritical :=
  lt_trans zero_lt_one one_lt_twoOneOneCritical

/-- The upper fold threshold is strictly decreasing on
`(0, twoOneOneCritical]` in the discount. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_lt_of_lt_of_le_critical
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : r₁ < r₂) (hr₂c : r₂ ≤ twoOneOneCritical) :
    stockOwnFoldStrengthThreshold 2 1 r₂ 1 <
      stockOwnFoldStrengthThreshold 2 1 r₁ 1 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 1) (γr₁ := r₂) (γr₂ := r₁) (η := 1)
    (by norm_num) (by norm_num) hr₂ hr₁]
  exact stockOwnLossRatio_two_one_one_lt_of_lt_of_le_critical
    hr₁ h₁₂ hr₂c

/-- The upper fold threshold is strictly increasing on
`[twoOneOneCritical, ∞)` in the discount. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_lt_of_critical_le
    {r₁ r₂ : ℝ} (hc : twoOneOneCritical ≤ r₁) (h₁₂ : r₁ < r₂) :
    stockOwnFoldStrengthThreshold 2 1 r₁ 1 <
      stockOwnFoldStrengthThreshold 2 1 r₂ 1 := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le zero_lt_twoOneOneCritical hc
  have hr₂ : 0 < r₂ := lt_trans hr₁ h₁₂
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (γh := 2) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 1)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_one_one_lt_of_critical_le hc h₁₂

/-- The upper fold threshold strictly exceeds its critical value at every
positive discount different from the critical discount. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_critical_lt_of_ne
    {r : ℝ} (hr : 0 < r) (hne : r ≠ twoOneOneCritical) :
    stockOwnFoldStrengthThreshold 2 1 twoOneOneCritical 1 <
      stockOwnFoldStrengthThreshold 2 1 r 1 := by
  rcases lt_or_gt_of_ne hne with hrc | hcr
  · exact stockOwnFoldStrengthThreshold_two_one_one_lt_of_lt_of_le_critical
      hr zero_lt_twoOneOneCritical hrc le_rfl
  · exact stockOwnFoldStrengthThreshold_two_one_one_lt_of_critical_le
      le_rfl hcr

/-- The critical discount is the global minimum of the upper fold threshold
on positive discounts. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_critical_le
    {r : ℝ} (hr : 0 < r) :
    stockOwnFoldStrengthThreshold 2 1 twoOneOneCritical 1 ≤
      stockOwnFoldStrengthThreshold 2 1 r 1 := by
  rcases eq_or_ne r twoOneOneCritical with h | h
  · rw [h]
  · exact (stockOwnFoldStrengthThreshold_two_one_one_critical_lt_of_ne
      hr h).le

/-- The lower fold threshold is strictly increasing on
`(0, twoOneOneCritical]` in the discount. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_lt_of_lt_of_le_critical
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : r₁ < r₂) (hr₂c : r₂ ≤ twoOneOneCritical) :
    stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1 <
      stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 1) (γr₁ := r₁) (γr₂ := r₂) (η := 1)
    (by norm_num) (by norm_num) hr₁ hr₂]
  exact stockOwnLossRatio_two_one_one_lt_of_lt_of_le_critical
    hr₁ h₁₂ hr₂c

/-- The lower fold threshold is strictly decreasing on
`[twoOneOneCritical, ∞)` in the discount. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_lt_of_critical_le
    {r₁ r₂ : ℝ} (hc : twoOneOneCritical ≤ r₁) (h₁₂ : r₁ < r₂) :
    stockOwnFoldLowerStrengthThreshold 2 1 r₂ 1 <
      stockOwnFoldLowerStrengthThreshold 2 1 r₁ 1 := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le zero_lt_twoOneOneCritical hc
  have hr₂ : 0 < r₂ := lt_trans hr₁ h₁₂
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (γh := 2) (ζ := 1) (γr₁ := r₂) (γr₂ := r₁) (η := 1)
    (by norm_num) (by norm_num) hr₂ hr₁]
  exact stockOwnLossRatio_two_one_one_lt_of_critical_le hc h₁₂

/-- Strict global maximality of the lower fold threshold at the critical
discount. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_lt_critical_of_ne
    {r : ℝ} (hr : 0 < r) (hne : r ≠ twoOneOneCritical) :
    stockOwnFoldLowerStrengthThreshold 2 1 r 1 <
      stockOwnFoldLowerStrengthThreshold 2 1 twoOneOneCritical 1 := by
  rcases lt_or_gt_of_ne hne with hrc | hcr
  · exact stockOwnFoldLowerStrengthThreshold_two_one_one_lt_of_lt_of_le_critical
      hr zero_lt_twoOneOneCritical hrc le_rfl
  · exact stockOwnFoldLowerStrengthThreshold_two_one_one_lt_of_critical_le
      le_rfl hcr

/-- The critical discount is the global maximum of the lower fold threshold
on positive discounts. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_le_critical
    {r : ℝ} (hr : 0 < r) :
    stockOwnFoldLowerStrengthThreshold 2 1 r 1 ≤
      stockOwnFoldLowerStrengthThreshold 2 1 twoOneOneCritical 1 := by
  rcases eq_or_ne r twoOneOneCritical with h | h
  · rw [h]
  · exact (stockOwnFoldLowerStrengthThreshold_two_one_one_lt_critical_of_ne
      hr h).le

/-- Exact critical value of the upper fold threshold, in terms of the
critical loss ratio `2 - sqrt 21 / 3`. -/
theorem stockOwnFoldStrengthThreshold_two_one_one_critical_value :
    stockOwnFoldStrengthThreshold 2 1 twoOneOneCritical 1 =
      Real.log 2 *
        (1 + Real.sqrt (2 - Real.sqrt 21 / 3)) /
          (1 - Real.sqrt (2 - Real.sqrt 21 / 3)) := by
  have hH : 0 ≤ stockHoldLoss 2 1 twoOneOneCritical 1 :=
    (stockHoldLoss_pos (by norm_num) (le_of_lt zero_lt_twoOneOneCritical)).le
  have hU : 0 < stockUseLoss 2 1 twoOneOneCritical 1 :=
    stockUseLoss_pos (by norm_num) (le_of_lt zero_lt_twoOneOneCritical)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_two_one_one_critical_value]

/-- Exact critical value of the lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_two_one_one_critical_value :
    stockOwnFoldLowerStrengthThreshold 2 1 twoOneOneCritical 1 =
      Real.log 2 *
        (1 - Real.sqrt (2 - Real.sqrt 21 / 3)) /
          (1 + Real.sqrt (2 - Real.sqrt 21 / 3)) := by
  have hH : 0 ≤ stockHoldLoss 2 1 twoOneOneCritical 1 :=
    (stockHoldLoss_pos (by norm_num) (le_of_lt zero_lt_twoOneOneCritical)).le
  have hU : 0 < stockUseLoss 2 1 twoOneOneCritical 1 :=
    stockUseLoss_pos (by norm_num) (le_of_lt zero_lt_twoOneOneCritical)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_two_one_one_critical_value]

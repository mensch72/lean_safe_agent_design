import Trial.Power.OwnReference.LossRatioEqualityRefinements
import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaries

/-!
# Comparative statics of the lower own-reference fold threshold

The upper and lower zero-discriminant strengths have product `(log 2)²`.
Consequently every comparison of the upper threshold reverses to a comparison
of the lower threshold.  This file records the resulting lower-threshold
sensitivity results, including the strict and equality refinements in `γr`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldLowerSensitivity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldSensitivity
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.LossRatioEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

/-- A non-strict upper-threshold comparison reverses for the lower threshold. -/
lemma stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hA : stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ ≤
      stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ ≤
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
  have hA₂ : 0 < stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ :=
    stockOwnFoldStrengthThreshold_pos hγh₂ hθ₂ hγr₂
  have hB₁ : 0 < stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ :=
    stockOwnFoldLowerStrengthThreshold_pos hγh₁ hθ₁ hγr₁
  have hprod₁ := stockOwnFoldStrengthThreshold_mul_lower
    (γh := γh₁) (ζ := ζ₁) (γr := γr₁) (η := η₁) hγh₁ hθ₁ hγr₁
  have hprod₂ := stockOwnFoldStrengthThreshold_mul_lower
    (γh := γh₂) (ζ := ζ₂) (γr := γr₂) (η := η₂) hγh₂ hθ₂ hγr₂
  have hmul : stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
      stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ ≤
    stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
    calc
      stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
          stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ ≤
        stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ *
          stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ :=
        mul_le_mul_of_nonneg_right hA hB₁.le
      _ = (Real.log 2) ^ 2 := hprod₁
      _ = stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
          stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := hprod₂.symm
  exact le_of_mul_le_mul_left hmul hA₂

/-- A strict upper-threshold comparison reverses strictly for the lower one. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt_general
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hA : stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ <
      stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ <
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
  have hA₂ : 0 < stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ :=
    stockOwnFoldStrengthThreshold_pos hγh₂ hθ₂ hγr₂
  have hB₁ : 0 < stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ :=
    stockOwnFoldLowerStrengthThreshold_pos hγh₁ hθ₁ hγr₁
  have hprod₁ := stockOwnFoldStrengthThreshold_mul_lower
    (γh := γh₁) (ζ := ζ₁) (γr := γr₁) (η := η₁) hγh₁ hθ₁ hγr₁
  have hprod₂ := stockOwnFoldStrengthThreshold_mul_lower
    (γh := γh₂) (ζ := ζ₂) (γr := γr₂) (η := η₂) hγh₂ hθ₂ hγr₂
  have hmul : stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
      stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ <
    stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
    calc
      stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
          stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ <
        stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ *
          stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ :=
        mul_lt_mul_of_pos_right hA hB₁
      _ = (Real.log 2) ^ 2 := hprod₁
      _ = stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ *
          stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := hprod₂.symm
  exact lt_of_mul_lt_mul_left hmul hA₂.le

/-- The lower fold threshold increases when the relative loss gap increases. -/
lemma stockOwnFoldLowerStrengthThreshold_le_of_lossRatio_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hR : (stockUseLoss γh₁ ζ₁ γr₁ η₁ - stockHoldLoss γh₁ ζ₁ γr₁ η₁) /
        stockHoldLoss γh₁ ζ₁ γr₁ η₁ ≤
      (stockUseLoss γh₂ ζ₂ γr₂ η₂ - stockHoldLoss γh₂ ζ₂ γr₂ η₂) /
        stockHoldLoss γh₂ ζ₂ γr₂ η₂) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ ≤
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    hγh₁ hθ₁ hγh₂ hθ₂ hγr₁ hγr₂
    (stockOwnFoldStrengthThreshold_le_of_lossRatio_le
      hγh₁ hθ₁ hγh₂ hθ₂ hγr₁ hγr₂ hR)

/-- Strict growth of the relative loss gap strictly raises the lower threshold. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_of_lossRatio_lt
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hR : (stockUseLoss γh₁ ζ₁ γr₁ η₁ - stockHoldLoss γh₁ ζ₁ γr₁ η₁) /
        stockHoldLoss γh₁ ζ₁ γr₁ η₁ <
      (stockUseLoss γh₂ ζ₂ γr₂ η₂ - stockHoldLoss γh₂ ζ₂ γr₂ η₂) /
        stockHoldLoss γh₂ ζ₂ γr₂ η₂) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr₁ η₁ <
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr₂ η₂ := by
  exact stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt_general
    hγh₁ hθ₁ hγh₂ hθ₂ hγr₁ hγr₂
    (stockOwnFoldStrengthThreshold_lt_of_lossRatio_lt
      hγh₁ hθ₁ hγh₂ hθ₂ hγr₁ hγr₂ hR)

/-- Comparison of the lower threshold from comparisons of the two negative
powers entering the pure losses. -/
lemma stockOwnFoldLowerStrengthThreshold_le_of_powers_le
    {γh₁ γh₂ ζ₁ ζ₂ γr η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr : 0 < γr)
    (ha : (stockStartCount γh₂ ζ₂) ^ (-(η₂ / ζ₂)) ≤
      (stockStartCount γh₁ ζ₁) ^ (-(η₁ / ζ₁)))
    (hb : (2 : ℝ) ^ (-(η₂ / ζ₂)) ≤ (2 : ℝ) ^ (-(η₁ / ζ₁))) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ₁ γr η₁ ≤
      stockOwnFoldLowerStrengthThreshold γh₂ ζ₂ γr η₂ := by
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    hγh₁ hθ₁ hγh₂ hθ₂ hγr hγr
    (stockOwnFoldStrengthThreshold_le_of_powers_le
      hγh₁ hθ₁ hγh₂ hθ₂ hγr ha hb)

/-- Increasing the human-stock strength raises the lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_le_of_gammah_le
    {γh₁ γh₂ ζ γr η : ℝ}
    (hγh₁ : 0 < γh₁) (hγh : γh₁ ≤ γh₂)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    stockOwnFoldLowerStrengthThreshold γh₁ ζ γr η ≤
      stockOwnFoldLowerStrengthThreshold γh₂ ζ γr η := by
  have hγh₂ : 0 < γh₂ := hγh₁.trans_le hγh
  have hθ : 0 < η / ζ := div_pos hη hζ
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    hγh₁ hθ hγh₂ hθ hγr hγr
    (stockOwnFoldStrengthThreshold_le_of_gammah_le hγh₁ hγh hζ hη hγr)

/-- Increasing `η` raises the lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_le_of_eta_le
    {γh ζ γr η₁ η₂ : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr)
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η₁ ≤
      stockOwnFoldLowerStrengthThreshold γh ζ γr η₂ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    hγh (div_pos hη₁ hζ) hγh (div_pos hη₂ hζ) hγr hγr
    (stockOwnFoldStrengthThreshold_le_of_eta_le hγh hζ hγr hη₁ hη)

/-- Increasing `ζ` lowers the lower fold threshold. -/
theorem stockOwnFoldLowerStrengthThreshold_le_of_zeta_le
    {γh ζ₁ ζ₂ γr η : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr)
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    stockOwnFoldLowerStrengthThreshold γh ζ₂ γr η ≤
      stockOwnFoldLowerStrengthThreshold γh ζ₁ γr η := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    (γh₁ := γh) (ζ₁ := ζ₂) (γr₁ := γr) (η₁ := η)
    (γh₂ := γh) (ζ₂ := ζ₁) (γr₂ := γr) (η₂ := η)
    hγh (div_pos hη hζ₂) hγh (div_pos hη hζ₁) hγr hγr
    (stockOwnFoldStrengthThreshold_le_of_zeta_le hγh hη hγr hζ₁ hζ)

/-- Conditional monotonicity of the lower fold threshold in `γr`. -/
theorem stockOwnFoldLowerStrengthThreshold_le_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η ≤
      stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η := by
  have hγr₂ : 0 < γr₂ := hγr₁.trans_le hγr
  exact stockOwnFoldLowerStrengthThreshold_le_of_upper_le_general
    hγh hθ hγh hθ hγr₁ hγr₂
    (stockOwnFoldStrengthThreshold_le_of_gammar_le_of_lossC_le_lossS
      hγh hθ hγr₁ hγr hcS)

/-- Conditional strict monotonicity of the lower fold threshold in `γr`. -/
theorem stockOwnFoldLowerStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ < γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η <
      stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η := by
  have hγr₂ : 0 < γr₂ := hγr₁.trans hγr
  exact stockOwnFoldLowerStrengthThreshold_lt_of_upper_lt_general
    hγh hθ hγh hθ hγr₁ hγr₂
    (stockOwnFoldStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ hγr hcS)

/-- For ordered positive discounts, equality of the lower thresholds holds
exactly when the discounts coincide, under `stockLossC ≤ stockLossS`. -/
theorem stockOwnFoldLowerStrengthThreshold_eq_iff_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η =
      stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η ↔ γr₁ = γr₂ := by
  constructor
  · intro heq
    by_contra hne
    have hlt : γr₁ < γr₂ := lt_of_le_of_ne hγr hne
    exact (ne_of_lt (stockOwnFoldLowerStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ hlt hcS)) heq.symm
  · rintro rfl
    rfl

/-- For ordered positive discounts, strict growth of the lower threshold is
exactly strict growth of the discount, under `stockLossC ≤ stockLossS`. -/
theorem stockOwnFoldLowerStrengthThreshold_lt_iff_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η <
      stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η ↔ γr₁ < γr₂ := by
  constructor
  · intro h
    by_contra! hn
    have heq : γr₁ = γr₂ := le_antisymm hγr hn
    subst γr₂
    exact (lt_irrefl _ h)
  · intro h
    exact stockOwnFoldLowerStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ h hcS

end SafeAgents.StockChain.OwnFixedPoint.FoldLowerSensitivity

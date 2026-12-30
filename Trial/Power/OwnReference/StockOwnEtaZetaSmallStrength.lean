import Trial.Power.OwnReference.StockOwnComparativeStatics
import Trial.Power.OwnReference.StockOwnSmallBeta
import Trial.Power.OwnReference.AbstractFixedPointSelection

/-!
# Uniform small-strength uniqueness on `η` and `ζ` parameter rays

The two negative powers decrease when `η` increases and increase when `ζ`
increases.  The loss gap increases when either power decreases, while the hold
loss decreases.  Consequently the gap/hold-loss ratio is largest at the right
endpoint in `η` and at the left endpoint in `ζ`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

open Set
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics

/-- The full hold loss expanded in the two negative powers. -/
theorem stockHoldLoss_eq_powers (γh ζ γr η : ℝ) :
    stockHoldLoss γh ζ γr η =
      (stockStartCount γh ζ) ^ (-(η / ζ)) * (1 + γr) +
        γr * γr * (2 : ℝ) ^ (-(η / ζ)) := by
  simp only [stockHoldLoss, stockHoldTailLoss]
  ring

/-- The use/hold loss gap expanded in the two negative powers. -/
theorem stockUseLoss_sub_stockHoldLoss_eq_powers (γh ζ γr η : ℝ) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 - (stockStartCount γh ζ) ^ (-(η / ζ))) +
        γr * γr * (1 - (2 : ℝ) ^ (-(η / ζ))) := by
  simp only [stockUseLoss, stockHoldLoss, stockUseTailLoss, stockHoldTailLoss]
  ring

/-- If the second parameter tuple has smaller negative powers, its loss-gap /
hold-loss ratio is larger. -/
theorem stockLossRatio_le_of_powers_le
    {γh₁ γh₂ ζ₁ ζ₂ η₁ η₂ γr : ℝ}
    (hγr : 0 ≤ γr)
    (hH₁ : 0 < stockHoldLoss γh₁ ζ₁ γr η₁)
    (hH₂ : 0 < stockHoldLoss γh₂ ζ₂ γr η₂)
    (hD₂ : 0 ≤ stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂)
    (ha : (stockStartCount γh₂ ζ₂) ^ (-(η₂ / ζ₂)) ≤
      (stockStartCount γh₁ ζ₁) ^ (-(η₁ / ζ₁)))
    (hb : (2 : ℝ) ^ (-(η₂ / ζ₂)) ≤ (2 : ℝ) ^ (-(η₁ / ζ₁))) :
    (stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁) /
        stockHoldLoss γh₁ ζ₁ γr η₁ ≤
      (stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂) /
        stockHoldLoss γh₂ ζ₂ γr η₂ := by
  have hH : stockHoldLoss γh₂ ζ₂ γr η₂ ≤ stockHoldLoss γh₁ ζ₁ γr η₁ := by
    rw [stockHoldLoss_eq_powers γh₂ ζ₂ γr η₂,
      stockHoldLoss_eq_powers γh₁ ζ₁ γr η₁]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ha (by linarith))
      (mul_le_mul_of_nonneg_left hb (mul_nonneg hγr hγr))
  have hD : stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁ ≤
      stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂ := by
    rw [stockUseLoss_sub_stockHoldLoss_eq_powers γh₁ ζ₁ γr η₁,
      stockUseLoss_sub_stockHoldLoss_eq_powers γh₂ ζ₂ γr η₂]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) hγr)
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hγr hγr))
  rw [div_le_div_iff₀ hH₁ hH₂]
  calc
    (stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁) *
        stockHoldLoss γh₂ ζ₂ γr η₂ ≤
      (stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂) *
        stockHoldLoss γh₂ ζ₂ γr η₂ :=
      mul_le_mul_of_nonneg_right hD hH₂.le
    _ ≤ (stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂) *
        stockHoldLoss γh₁ ζ₁ γr η₁ :=
      mul_le_mul_of_nonneg_left hH hD₂

/-- On `0 < η ≤ η₂`, the loss-gap ratio is bounded by its value at `η₂`. -/
theorem stockLossRatio_le_right_of_eta_le
    {γh ζ γr η η₂ : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    (hη : 0 < η) (hηle : η ≤ η₂) :
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η ≤
      (stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
        stockHoldLoss γh ζ γr η₂ := by
  have hη₂ : 0 < η₂ := hη.trans_le hηle
  apply stockLossRatio_le_of_powers_le hγr
  · exact stockHoldLoss_pos hγh.le hγr
  · exact stockHoldLoss_pos hγh.le hγr
  · exact sub_nonneg.mpr
      (stockHoldLoss_le_stockUseLoss hγh (div_pos hη₂ hζ) hγr)
  · exact stockStartCount_rpow_neg_div_le_of_eta_le hγh.le hζ hηle
  · exact two_rpow_neg_div_le_of_eta_le hζ hηle

/-- On `ζ₁ ≤ ζ`, the loss-gap ratio is bounded by its value at `ζ₁`. -/
theorem stockLossRatio_le_left_of_zeta_le
    {γh ζ ζ₁ γr η : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ) :
    (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η ≤
      (stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
        stockHoldLoss γh ζ₁ γr η := by
  apply stockLossRatio_le_of_powers_le hγr
  · exact stockHoldLoss_pos hγh.le hγr
  · exact stockHoldLoss_pos hγh.le hγr
  · exact sub_nonneg.mpr
      (stockHoldLoss_le_stockUseLoss hγh (div_pos hη hζ₁) hγr)
  · exact stockStartCount_rpow_neg_div_le_of_zeta_le hγh.le hη.le hζ₁ hζle
  · exact two_rpow_neg_div_le_of_zeta_le hη.le hζ₁ hζle

/-- A bound on a loss-gap ratio at another parameter gives the small-strength
hypothesis at the current parameter. -/
theorem small_beta_of_stockLossRatio_le
    {γh₁ γh₂ ζ₁ ζ₂ γr η₁ η₂ β : ℝ}
    (hH : 0 < stockHoldLoss γh₁ ζ₁ γr η₁) (hβ : 0 ≤ β)
    (hratio : (stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁) /
        stockHoldLoss γh₁ ζ₁ γr η₁ ≤
      (stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂) /
        stockHoldLoss γh₂ ζ₂ γr η₂)
    (hsmall : β *
        ((stockUseLoss γh₂ ζ₂ γr η₂ - stockHoldLoss γh₂ ζ₂ γr η₂) /
          stockHoldLoss γh₂ ζ₂ γr η₂) ≤ 4 * Real.log 2) :
    β * (stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁) ≤
      4 * Real.log 2 * stockHoldLoss γh₁ ζ₁ γr η₁ := by
  have h := (mul_le_mul_of_nonneg_left hratio hβ).trans hsmall
  have heq : β *
      ((stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁) /
        stockHoldLoss γh₁ ζ₁ γr η₁) =
      (β * (stockUseLoss γh₁ ζ₁ γr η₁ - stockHoldLoss γh₁ ζ₁ γr η₁)) /
        stockHoldLoss γh₁ ζ₁ γr η₁ := by ring
  rw [heq] at h
  exact (div_le_iff₀ hH).mp h

/-- Uniform existence and uniqueness for every `0 < η ≤ η₂`, with the
small-strength threshold evaluated only at the right endpoint `η₂`. -/
theorem existsUnique_stockOwnFixedPoint_of_eta_le
    {γh ζ γr η η₂ β : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    (hη : 0 < η) (hηle : η ≤ η₂) (hβ : 0 ≤ β)
    (hsmall : β *
        ((stockUseLoss γh ζ γr η₂ - stockHoldLoss γh ζ γr η₂) /
          stockHoldLoss γh ζ γr η₂) ≤ 4 * Real.log 2) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr
  have hsmall' : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η :=
    small_beta_of_stockLossRatio_le hH hβ
      (stockLossRatio_le_right_of_eta_le hγh hζ hγr hη hηle) hsmall
  obtain ⟨x, hx, _, _⟩ := exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
  exact ⟨x, hx, fun y hy =>
    SmallBeta.stockOwnFixedPoint_unique_of_small_beta hγh hθ hγr hβ hsmall' hy hx⟩

/-- Uniform existence and uniqueness for every `ζ₁ ≤ ζ`, with the
small-strength threshold evaluated only at the left endpoint `ζ₁`. -/
theorem existsUnique_stockOwnFixedPoint_of_zeta_le
    {γh ζ ζ₁ γr η β : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hζ₁ : 0 < ζ₁) (hζle : ζ₁ ≤ ζ) (hβ : 0 ≤ β)
    (hsmall : β *
        ((stockUseLoss γh ζ₁ γr η - stockHoldLoss γh ζ₁ γr η) /
          stockHoldLoss γh ζ₁ γr η) ≤ 4 * Real.log 2) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  have hζ : 0 < ζ := hζ₁.trans_le hζle
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr
  have hsmall' : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η :=
    small_beta_of_stockLossRatio_le hH hβ
      (stockLossRatio_le_left_of_zeta_le hγh hη hγr hζ₁ hζle) hsmall
  obtain ⟨x, hx, _, _⟩ := exists_stockOwnFixedPoint hγh hζ hθ hγr hβ
  exact ⟨x, hx, fun y hy =>
    SmallBeta.stockOwnFixedPoint_unique_of_small_beta hγh hθ hγr hβ hsmall' hy hx⟩

end SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy

import Trial.Power.OwnReference.StockOwnFoldSensitivity

/-!
# Equality and strictness refinements for the own-reference loss ratio

The cross-product behind the quadratic loss-ratio comparison has a strictly
positive factor whenever `S < 1`.  Consequently distinct nonnegative robot
discounts give a strict ratio comparison when `c ≤ S`, including the boundary
case `c = S`.  The square-root fold threshold inherits the corresponding strict
comparison and exact equality characterisation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.LossRatioEqualityRefinements

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldSensitivity
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

/-- Strict growth of the quadratic relative loss gap when `c ≤ S` and `r < s`.
The constant term `S * (1 - S)` makes the factored bracket strictly positive,
so no strict inequality between `c` and `S` is needed. -/
lemma quadraticLossRatio_lt_of_lt_of_c_le_S
    {S c r s : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hcS : c ≤ S)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r < s) :
    (r * (1 - S) + r ^ 2 * (1 - c)) / (S * (1 + r) + c * r ^ 2) <
      (s * (1 - S) + s ^ 2 * (1 - c)) / (S * (1 + s) + c * s ^ 2) := by
  have hHr : 0 < S * (1 + r) + c * r ^ 2 := by positivity
  have hHs : 0 < S * (1 + s) + c * s ^ 2 := by positivity
  rw [div_lt_div_iff₀ hHr hHs]
  have hbracket : 0 < S * (1 - S) + S * (1 - c) * (r + s) + (S - c) * r * s := by
    have h₁ : 0 < S * (1 - S) := mul_pos hS (sub_pos.mpr hS1)
    have h₂ : 0 ≤ S * (1 - c) * (r + s) :=
      mul_nonneg (mul_nonneg hS.le (sub_nonneg.mpr hc1)) (add_nonneg hr hs)
    have h₃ : 0 ≤ (S - c) * r * s :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hcS) hr) hs
    linarith
  have hfactor :
      (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) =
      (s - r) * (S * (1 - S) + S * (1 - c) * (r + s) + (S - c) * r * s) := by
    ring
  have hprod := mul_pos (sub_pos.mpr hrs) hbracket
  nlinarith

/-- For ordered nonnegative discounts, equality of the quadratic relative loss
ratios holds exactly when the discounts coincide. -/
lemma quadraticLossRatio_eq_iff_of_le_of_c_le_S
    {S c r s : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hcS : c ≤ S)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    (r * (1 - S) + r ^ 2 * (1 - c)) / (S * (1 + r) + c * r ^ 2) =
      (s * (1 - S) + s ^ 2 * (1 - c)) / (S * (1 + s) + c * s ^ 2) ↔ r = s := by
  constructor
  · intro heq
    by_contra hne
    have hlt : r < s := lt_of_le_of_ne hrs hne
    exact (ne_of_lt (quadraticLossRatio_lt_of_lt_of_c_le_S
      hS hS1 hc hc1 hcS hr hs hlt)) heq
  · rintro rfl
    rfl

/-- The actual own-reference relative loss gap grows strictly with `γr` when
`stockLossC ≤ stockLossS`. -/
lemma stockOwnLossRatio_lt_of_gammar_lt_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 ≤ γr₁) (hγr₂ : 0 ≤ γr₂) (hγr : γr₁ < γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    (stockUseLoss γh ζ γr₁ η - stockHoldLoss γh ζ γr₁ η) /
        stockHoldLoss γh ζ γr₁ η <
      (stockUseLoss γh ζ γr₂ η - stockHoldLoss γh ζ γr₂ η) /
        stockHoldLoss γh ζ γr₂ η := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockUseLoss_sub_stockHoldLoss_eq,
    stockHoldLoss_eq_formula, stockHoldLoss_eq_formula]
  exact quadraticLossRatio_lt_of_lt_of_c_le_S
    (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
    (stockLossC_pos ζ η) (stockLossC_lt_one hθ).le hcS hγr₁ hγr₂ hγr

/-- For ordered nonnegative discounts, the actual relative loss ratios are equal
exactly when the discounts coincide, under `stockLossC ≤ stockLossS`. -/
lemma stockOwnLossRatio_eq_iff_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 ≤ γr₁) (hγr₂ : 0 ≤ γr₂) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    (stockUseLoss γh ζ γr₁ η - stockHoldLoss γh ζ γr₁ η) /
        stockHoldLoss γh ζ γr₁ η =
      (stockUseLoss γh ζ γr₂ η - stockHoldLoss γh ζ γr₂ η) /
        stockHoldLoss γh ζ γr₂ η ↔ γr₁ = γr₂ := by
  constructor
  · intro heq
    by_contra hne
    have hlt : γr₁ < γr₂ := lt_of_le_of_ne hγr hne
    exact (ne_of_lt (stockOwnLossRatio_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ hγr₂ hlt hcS)) heq
  · rintro rfl
    rfl

/-- The square-root threshold strictly decreases when the relative loss gap
strictly increases.  All denominators are positive under the stated hypotheses. -/
lemma sqrtThreshold_lt_of_lossRatio_lt
    {L H₁ U₁ H₂ U₂ : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hHU₁ : H₁ < U₁) (hHU₂ : H₂ < U₂) (hL : 0 < L)
    (hR : (U₁ - H₁) / H₁ < (U₂ - H₂) / H₂) :
    L * (Real.sqrt U₂ + Real.sqrt H₂) / (Real.sqrt U₂ - Real.sqrt H₂) <
      L * (Real.sqrt U₁ + Real.sqrt H₁) / (Real.sqrt U₁ - Real.sqrt H₁) := by
  have hU₁ : 0 < U₁ := hH₁.trans hHU₁
  have hU₂ : 0 < U₂ := hH₂.trans hHU₂
  have hden₁ : 0 < Real.sqrt U₁ - Real.sqrt H₁ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hH₁.le hHU₁)
  have hden₂ : 0 < Real.sqrt U₂ - Real.sqrt H₂ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hH₂.le hHU₂)
  have hratio : U₁ * H₂ < U₂ * H₁ := by
    rw [div_lt_div_iff₀ hH₁ hH₂] at hR
    nlinarith
  have hprod : H₂ * U₁ < H₁ * U₂ := by
    nlinarith
  have hsqrt := Real.sqrt_lt_sqrt (mul_nonneg hH₂.le hU₁.le) hprod
  rw [Real.sqrt_mul hH₂.le, Real.sqrt_mul hH₁.le] at hsqrt
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hid :
      (L * (Real.sqrt U₁ + Real.sqrt H₁)) *
          (Real.sqrt U₂ - Real.sqrt H₂) -
        (L * (Real.sqrt U₂ + Real.sqrt H₂)) *
          (Real.sqrt U₁ - Real.sqrt H₁) =
      2 * L * (Real.sqrt H₁ * Real.sqrt U₂ - Real.sqrt H₂ * Real.sqrt U₁) := by
    ring
  have hpos : 0 < 2 * L *
      (Real.sqrt H₁ * Real.sqrt U₂ - Real.sqrt H₂ * Real.sqrt U₁) :=
    mul_pos (by positivity) (sub_pos.mpr hsqrt)
  nlinarith

/-- Strict comparison of the actual fold thresholds from a strict comparison of
their relative loss gaps. -/
lemma stockOwnFoldStrengthThreshold_lt_of_lossRatio_lt
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hR : (stockUseLoss γh₁ ζ₁ γr₁ η₁ - stockHoldLoss γh₁ ζ₁ γr₁ η₁) /
        stockHoldLoss γh₁ ζ₁ γr₁ η₁ <
      (stockUseLoss γh₂ ζ₂ γr₂ η₂ - stockHoldLoss γh₂ ζ₂ γr₂ η₂) /
        stockHoldLoss γh₂ ζ₂ γr₂ η₂) :
    stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ <
      stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ := by
  apply sqrtThreshold_lt_of_lossRatio_lt
    (stockHoldLoss_pos hγh₁.le hγr₁.le) (stockHoldLoss_pos hγh₂.le hγr₂.le)
    (stockHoldLoss_lt_stockUseLoss hγh₁ hθ₁ hγr₁)
    (stockHoldLoss_lt_stockUseLoss hγh₂ hθ₂ hγr₂)
    (Real.log_pos (by norm_num))
  exact hR

/-- Conditional strict antitonicity of the fold threshold in `γr`.  Equality
`stockLossC = stockLossS` is allowed. -/
lemma stockOwnFoldStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ < γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldStrengthThreshold γh ζ γr₂ η <
      stockOwnFoldStrengthThreshold γh ζ γr₁ η := by
  have hγr₂ : 0 < γr₂ := hγr₁.trans hγr
  apply stockOwnFoldStrengthThreshold_lt_of_lossRatio_lt
    hγh hθ hγh hθ hγr₁ hγr₂
  exact stockOwnLossRatio_lt_of_gammar_lt_of_lossC_le_lossS
    hγh hθ hγr₁.le hγr₂.le hγr hcS

/-- For ordered positive discounts, equality of the conditionally antitone fold
thresholds holds exactly when the discounts coincide. -/
lemma stockOwnFoldStrengthThreshold_eq_iff_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldStrengthThreshold γh ζ γr₂ η =
      stockOwnFoldStrengthThreshold γh ζ γr₁ η ↔ γr₁ = γr₂ := by
  constructor
  · intro heq
    by_contra hne
    have hlt : γr₁ < γr₂ := lt_of_le_of_ne hγr hne
    exact (ne_of_lt (stockOwnFoldStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ hlt hcS)) heq
  · rintro rfl
    rfl

/-- For ordered positive discounts, strict decrease of the conditionally
antitone fold threshold is equivalent to strict growth of the discount. -/
lemma stockOwnFoldStrengthThreshold_lt_iff_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldStrengthThreshold γh ζ γr₂ η <
      stockOwnFoldStrengthThreshold γh ζ γr₁ η ↔ γr₁ < γr₂ := by
  constructor
  · intro h
    by_contra! hn
    have heq : γr₁ = γr₂ := le_antisymm hγr hn
    subst γr₂
    exact (lt_irrefl _ h)
  · intro h
    exact stockOwnFoldStrengthThreshold_lt_of_gammar_lt_of_lossC_le_lossS
      hγh hθ hγr₁ h hcS

end SafeAgents.StockChain.OwnFixedPoint.LossRatioEqualityRefinements

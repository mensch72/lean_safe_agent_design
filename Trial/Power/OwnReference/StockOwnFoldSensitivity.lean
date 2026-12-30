import Trial.Power.OwnReference.StockOwnFoldQuadratic
import Trial.Power.OwnReference.StockOwnEtaZetaSmallStrength
import Trial.Power.OwnReference.StockOwnGammaRSmallStrength

/-!
# Comparative statics of the own-reference fold-strength threshold

Write `H` and `U` for the pure hold and use losses.  The explicit threshold is
a strictly decreasing function of the relative loss gap `(U - H) / H`.
This file proves that comparison algebraically and applies it to the parameter
channels.  In particular, the threshold is antitone in `γh` and `η`, monotone
in `ζ`, and antitone in `γr` when `stockLossC ≤ stockLossS`.  The last
hypothesis is essential: the final section gives a concrete slice in which the
threshold is not monotone in `γr` in either direction.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldSensitivity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open Set Filter
open scoped Topology

/-- The square-root threshold decreases when the relative loss gap increases.
All denominators are positive under the stated hypotheses. -/
lemma sqrtThreshold_le_of_lossRatio_le
    {L H₁ U₁ H₂ U₂ : ℝ}
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hHU₁ : H₁ < U₁) (hHU₂ : H₂ < U₂) (hL : 0 < L)
    (hR : (U₁ - H₁) / H₁ ≤ (U₂ - H₂) / H₂) :
    L * (Real.sqrt U₂ + Real.sqrt H₂) / (Real.sqrt U₂ - Real.sqrt H₂) ≤
      L * (Real.sqrt U₁ + Real.sqrt H₁) / (Real.sqrt U₁ - Real.sqrt H₁) := by
  have hden₁ : 0 < Real.sqrt U₁ - Real.sqrt H₁ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hH₁.le hHU₁)
  have hden₂ : 0 < Real.sqrt U₂ - Real.sqrt H₂ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hH₂.le hHU₂)
  have hratio : U₁ * H₂ ≤ U₂ * H₁ := by
    rw [div_le_div_iff₀ hH₁ hH₂] at hR
    nlinarith
  have hprod : H₂ * U₁ ≤ H₁ * U₂ := by
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul hH₂.le, Real.sqrt_mul hH₁.le] at hsqrt
  rw [div_le_div_iff₀ hden₂ hden₁]
  have hid :
      (L * (Real.sqrt U₁ + Real.sqrt H₁)) *
          (Real.sqrt U₂ - Real.sqrt H₂) -
        (L * (Real.sqrt U₂ + Real.sqrt H₂)) *
          (Real.sqrt U₁ - Real.sqrt H₁) =
      2 * L * (Real.sqrt H₁ * Real.sqrt U₂ - Real.sqrt H₂ * Real.sqrt U₁) := by
    ring
  have hnonneg : 0 ≤ 2 * L *
      (Real.sqrt H₁ * Real.sqrt U₂ - Real.sqrt H₂ * Real.sqrt U₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt)
  nlinarith

/-- Comparison of the actual own-reference fold thresholds from a comparison
of their relative loss gaps. -/
lemma stockOwnFoldStrengthThreshold_le_of_lossRatio_le
    {γh₁ γh₂ ζ₁ ζ₂ γr₁ γr₂ η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂)
    (hR : (stockUseLoss γh₁ ζ₁ γr₁ η₁ - stockHoldLoss γh₁ ζ₁ γr₁ η₁) /
        stockHoldLoss γh₁ ζ₁ γr₁ η₁ ≤
      (stockUseLoss γh₂ ζ₂ γr₂ η₂ - stockHoldLoss γh₂ ζ₂ γr₂ η₂) /
        stockHoldLoss γh₂ ζ₂ γr₂ η₂) :
    stockOwnFoldStrengthThreshold γh₂ ζ₂ γr₂ η₂ ≤
      stockOwnFoldStrengthThreshold γh₁ ζ₁ γr₁ η₁ := by
  apply sqrtThreshold_le_of_lossRatio_le
    (stockHoldLoss_pos hγh₁.le hγr₁.le) (stockHoldLoss_pos hγh₂.le hγr₂.le)
    (stockHoldLoss_lt_stockUseLoss hγh₁ hθ₁ hγr₁)
    (stockHoldLoss_lt_stockUseLoss hγh₂ hθ₂ hγr₂)
    (Real.log_pos (by norm_num))
  exact hR

/-- If both negative powers decrease, the relative loss gap increases and hence
the explicit fold-strength threshold decreases. -/
lemma stockOwnFoldStrengthThreshold_le_of_powers_le
    {γh₁ γh₂ ζ₁ ζ₂ γr η₁ η₂ : ℝ}
    (hγh₁ : 0 < γh₁) (hθ₁ : 0 < η₁ / ζ₁)
    (hγh₂ : 0 < γh₂) (hθ₂ : 0 < η₂ / ζ₂) (hγr : 0 < γr)
    (ha : (stockStartCount γh₂ ζ₂) ^ (-(η₂ / ζ₂)) ≤
      (stockStartCount γh₁ ζ₁) ^ (-(η₁ / ζ₁)))
    (hb : (2 : ℝ) ^ (-(η₂ / ζ₂)) ≤ (2 : ℝ) ^ (-(η₁ / ζ₁))) :
    stockOwnFoldStrengthThreshold γh₂ ζ₂ γr η₂ ≤
      stockOwnFoldStrengthThreshold γh₁ ζ₁ γr η₁ := by
  apply stockOwnFoldStrengthThreshold_le_of_lossRatio_le
    hγh₁ hθ₁ hγh₂ hθ₂ hγr hγr
  apply stockLossRatio_le_of_powers_le hγr.le
  · exact stockHoldLoss_pos hγh₁.le hγr.le
  · exact stockHoldLoss_pos hγh₂.le hγr.le
  · exact sub_nonneg.mpr (stockHoldLoss_lt_stockUseLoss hγh₂ hθ₂ hγr).le
  · exact ha
  · exact hb

/-- Increasing the human-stock strength `γh` decreases the fold threshold. -/
theorem stockOwnFoldStrengthThreshold_le_of_gammah_le
    {γh₁ γh₂ ζ γr η : ℝ}
    (hγh₁ : 0 < γh₁) (hγh : γh₁ ≤ γh₂)
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    stockOwnFoldStrengthThreshold γh₂ ζ γr η ≤
      stockOwnFoldStrengthThreshold γh₁ ζ γr η := by
  have hγh₂ : 0 < γh₂ := hγh₁.trans_le hγh
  have hθ : 0 < η / ζ := div_pos hη hζ
  apply stockOwnFoldStrengthThreshold_le_of_powers_le hγh₁ hθ hγh₂ hθ hγr
  · exact stockStartCount_rpow_neg_div_le_of_gammah_le hγh₁.le hγh hζ.le hθ.le
  · exact le_rfl

/-- Increasing `η` decreases the fold threshold. -/
theorem stockOwnFoldStrengthThreshold_le_of_eta_le
    {γh ζ γr η₁ η₂ : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr)
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    stockOwnFoldStrengthThreshold γh ζ γr η₂ ≤
      stockOwnFoldStrengthThreshold γh ζ γr η₁ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  apply stockOwnFoldStrengthThreshold_le_of_powers_le
    hγh (div_pos hη₁ hζ) hγh (div_pos hη₂ hζ) hγr
  · exact stockStartCount_rpow_neg_div_le_of_eta_le hγh.le hζ hη
  · exact two_rpow_neg_div_le_of_eta_le hζ hη

/-- Increasing `ζ` increases the fold threshold. -/
theorem stockOwnFoldStrengthThreshold_le_of_zeta_le
    {γh ζ₁ ζ₂ γr η : ℝ}
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 < γr)
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    stockOwnFoldStrengthThreshold γh ζ₁ γr η ≤
      stockOwnFoldStrengthThreshold γh ζ₂ γr η := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hζ
  apply stockOwnFoldStrengthThreshold_le_of_powers_le
    (ζ₁ := ζ₂) (ζ₂ := ζ₁) hγh (div_pos hη hζ₂) hγh (div_pos hη hζ₁) hγr
  · exact stockStartCount_rpow_neg_div_le_of_zeta_le hγh.le hη.le hζ₁ hζ
  · exact two_rpow_neg_div_le_of_zeta_le hη.le hζ₁ hζ

/-- Cross-multiplied monotonicity of the quadratic relative loss gap in the
robot-discount parameter, under `c ≤ S`. -/
lemma quadraticLossRatio_le_of_le_of_c_le_S
    {S c r s : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hcS : c ≤ S)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    (r * (1 - S) + r ^ 2 * (1 - c)) / (S * (1 + r) + c * r ^ 2) ≤
      (s * (1 - S) + s ^ 2 * (1 - c)) / (S * (1 + s) + c * s ^ 2) := by
  have hHr : 0 < S * (1 + r) + c * r ^ 2 := by positivity
  have hHs : 0 < S * (1 + s) + c * s ^ 2 := by positivity
  rw [div_le_div_iff₀ hHr hHs]
  have hbracket : 0 ≤ S * (1 - S) + S * (1 - c) * (r + s) + (S - c) * r * s := by
    have h₁ : 0 ≤ S * (1 - S) := mul_nonneg hS.le (by linarith)
    have h₂ : 0 ≤ S * (1 - c) * (r + s) :=
      mul_nonneg (mul_nonneg hS.le (by linarith)) (add_nonneg hr hs)
    have h₃ : 0 ≤ (S - c) * r * s :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hcS) hr) hs
    linarith
  have hfactor :
      (s * (1 - S) + s ^ 2 * (1 - c)) * (S * (1 + r) + c * r ^ 2) -
        (r * (1 - S) + r ^ 2 * (1 - c)) * (S * (1 + s) + c * s ^ 2) =
      (s - r) * (S * (1 - S) + S * (1 - c) * (r + s) + (S - c) * r * s) := by
    ring
  have hprod := mul_nonneg (sub_nonneg.mpr hrs) hbracket
  nlinarith

/-- The actual relative loss gap increases with `γr` when `stockLossC ≤
stockLossS`. -/
lemma stockOwnLossRatio_le_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 ≤ γr₁) (hγr₂ : 0 ≤ γr₂) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    (stockUseLoss γh ζ γr₁ η - stockHoldLoss γh ζ γr₁ η) /
        stockHoldLoss γh ζ γr₁ η ≤
      (stockUseLoss γh ζ γr₂ η - stockHoldLoss γh ζ γr₂ η) /
        stockHoldLoss γh ζ γr₂ η := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockUseLoss_sub_stockHoldLoss_eq,
    stockHoldLoss_eq_formula, stockHoldLoss_eq_formula]
  exact quadraticLossRatio_le_of_le_of_c_le_S
    (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
    (stockLossC_pos ζ η) (stockLossC_lt_one hθ).le hcS hγr₁ hγr₂ hγr

/-- Conditional antitonicity of the fold threshold in `γr`.  The hypothesis
`stockLossC ≤ stockLossS` cannot be dropped; see the concrete counterexample
below. -/
theorem stockOwnFoldStrengthThreshold_le_of_gammar_le_of_lossC_le_lossS
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr : γr₁ ≤ γr₂)
    (hcS : stockLossC ζ η ≤ stockLossS γh ζ η) :
    stockOwnFoldStrengthThreshold γh ζ γr₂ η ≤
      stockOwnFoldStrengthThreshold γh ζ γr₁ η := by
  have hγr₂ : 0 < γr₂ := hγr₁.trans_le hγr
  apply stockOwnFoldStrengthThreshold_le_of_lossRatio_le hγh hθ hγh hθ hγr₁ hγr₂
  exact stockOwnLossRatio_le_of_gammar_le_of_lossC_le_lossS
    hγh hθ hγr₁.le hγr₂.le hγr hcS

/-- In the concrete slice `γh = 3`, `ζ = η = 1`, the threshold at `γr = 1`
 simplifies to `5 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_one_one :
    stockOwnFoldStrengthThreshold 3 1 1 1 = 5 * Real.log 2 := by
  norm_num [stockOwnFoldStrengthThreshold, stockUseLoss, stockHoldLoss,
    stockUseTailLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

/-- The same concrete threshold at `γr = 5/2` is again `5 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_five_halves_one :
    stockOwnFoldStrengthThreshold 3 1 (5 / 2) 1 = 5 * Real.log 2 := by
  norm_num [stockOwnFoldStrengthThreshold, stockUseLoss, stockHoldLoss,
    stockUseTailLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

/-- At the intermediate point `γr = 3/2`, the concrete threshold has a
strictly smaller exact radical expression. -/
theorem stockOwnFoldStrengthThreshold_three_one_three_halves_one :
    stockOwnFoldStrengthThreshold 3 1 (3 / 2) 1 =
      Real.log 2 * (4 + Real.sqrt 7) / (4 - Real.sqrt 7) := by
  have hH : stockHoldLoss 3 1 (3 / 2) 1 = 7 / 4 := by
    norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]
  have hU : stockUseLoss 3 1 (3 / 2) 1 = 4 := by
    norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
  have hsqrtU : Real.sqrt (4 : ℝ) = 2 := by norm_num
  have hsqrtH : Real.sqrt (7 / 4 : ℝ) = Real.sqrt 7 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  unfold stockOwnFoldStrengthThreshold
  rw [hH, hU, hsqrtU, hsqrtH]
  have hsqrt : Real.sqrt 7 < 8 / 3 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8 / 3)).2 (by norm_num)
  have hden : 2 - Real.sqrt 7 / 2 ≠ 0 := by linarith
  have hden' : 4 - Real.sqrt 7 ≠ 0 := by linarith
  rw [div_eq_div_iff hden hden']
  ring

/-- The middle value is strictly below `5 * log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_three_halves_one_lt :
    stockOwnFoldStrengthThreshold 3 1 (3 / 2) 1 < 5 * Real.log 2 := by
  rw [stockOwnFoldStrengthThreshold_three_one_three_halves_one]
  have hsqrt : Real.sqrt 7 < 8 / 3 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8 / 3)).2 (by norm_num)
  have hden : 0 < 4 - Real.sqrt 7 := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hden]
  nlinarith [mul_lt_mul_of_pos_left hsqrt hlog]

/-- On the concrete slice `γh = 3`, `ζ = η = 1`, the fold threshold is not
monotone in `γr`: it strictly decreases from `γr = 1` to `γr = 3/2`. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_one :
    ¬ Monotone (fun γr : ℝ => stockOwnFoldStrengthThreshold 3 1 γr 1) := by
  intro hmono
  have h := hmono (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  dsimp only at h
  rw [stockOwnFoldStrengthThreshold_three_one_one_one] at h
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_three_one_three_halves_one_lt) h

/-- The same concrete fold threshold is not antitone in `γr`: it strictly
increases from `γr = 3/2` to `γr = 5/2`. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_one :
    ¬ Antitone (fun γr : ℝ => stockOwnFoldStrengthThreshold 3 1 γr 1) := by
  intro hanti
  have h := hanti (show (3 / 2 : ℝ) ≤ 5 / 2 by norm_num)
  dsimp only at h
  rw [stockOwnFoldStrengthThreshold_three_one_five_halves_one] at h
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_three_one_three_halves_one_lt) h

end SafeAgents.StockChain.OwnFixedPoint.FoldSensitivity

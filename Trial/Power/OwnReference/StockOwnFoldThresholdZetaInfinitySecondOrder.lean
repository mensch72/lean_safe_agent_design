import Trial.Power.OwnReference.StockOwnFoldThresholdSecondOrder

/-!
# Threshold-level second-order expansions at large `ζ`

The merged large-`ζ` files bound the pure-loss ratio error by an explicit
multiple of `η / ζ`.  Composing that estimate with the quadratic Möbius
remainder bounds gives a genuine second-order threshold expansion: after
subtracting the linear term in the exact ratio defect, the remaining error is
bounded by the square of the same explicit ratio-error budget.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

/-- Second-order expansion of the lower own-reference fold threshold as
`ζ → ∞`.  The linear term uses the exact defect of the pure-loss ratio from
its limiting value; the remainder is quadratic in the merged explicit
`η / ζ` error budget. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_secondOrder_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) +
      Real.log 2 *
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
          foldLossRatio (stockZetaInfPower γh η) 1 γr) /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 + Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) ^ 2)| ≤
      (Real.log 2 *
        (1 + 2 * Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) ^ 3 *
          (1 + Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) ^ 2)) *
        ((1 / γr + γr / (1 + γr)) * (η / ζ)) ^ 2 := by
  rw [← foldLowerMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg (stockLossS_pos hγh.le).le
      (stockLossC_pos ζ η).le hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hmain := abs_foldLowerMobius_secondOrder_remainder_le_of_error
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio (stockZetaInfPower γh η) 1 γr)
    (E := (1 / γr + γr / (1 + γr)) * (η / ζ))
    hq0 hqinf (abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr)
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmain

/-- Second-order expansion of the upper own-reference fold threshold as
`ζ → ∞` in the nondegenerate regime `1 < γh`.  On this regime the varying
ratio lies below its positive limiting ratio, so the one-sided quadratic
Möbius remainder applies. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_atTop_secondOrder_le_of_one_lt
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hγh1 : 1 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) -
      Real.log 2 *
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
          foldLossRatio (stockZetaInfPower γh η) 1 γr) /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 - Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) ^ 2)| ≤
      (Real.log 2 *
        (1 + Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) ^ 3 *
          (1 - Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) ^ 3)) *
        ((1 / γr + γr / (1 + γr)) * (η / ζ)) ^ 2 := by
  rw [← foldUpperMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg (stockLossS_pos hγh.le).le
      (stockLossC_pos ζ η).le hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stock_zeta_le_limit_of_one_lt hγh hγh1 hζ hη hγr
  have hqinf1 : foldLossRatio (stockZetaInfPower γh η) 1 γr < 1 :=
    foldLossRatio_stockZetaInf_lt_one_of_one_lt hγh1 hη hγr
  have hmain := abs_foldUpperMobius_secondOrder_remainder_le_of_error
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio (stockZetaInfPower γh η) 1 γr)
    (E := (1 / γr + γr / (1 + γr)) * (η / ζ))
    hq0 hqinf hqle hqinf1
    (abs_foldLossRatio_stock_zeta_atTop_le hγh hζ hη hγr)
  rwa [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmain

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

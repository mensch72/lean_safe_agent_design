import Trial.Power.OwnReference.LossRatioExplicitSharpnessEight

/-!
# Peak laws and a rational counterexample for the fold-threshold separation

The upper and lower zero-discriminant strengths already have one-sided
monotonicity laws around the loss-ratio peak.  Their difference, the fold
threshold gap, inherits the opposite one-sided laws from the two summands:
it strictly decreases up to the peak and strictly increases afterwards.
Consequently the peak is its strict global minimum on positive robot
discounts.  The final section gives a fresh rational slice on which the gap
is neither monotone nor antitone globally.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldGapPeakAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessEight

variable {γh ζ η r s : ℝ}

/-- On the positive part of the interval below the loss-ratio peak, the upper
threshold decreases and the lower threshold increases.  Hence their separation
strictly decreases. -/
theorem stockOwnFoldThresholdGap_strictAntiOn_lossPeak_left
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictAntiOn (fun γr => stockOwnFoldThresholdGap γh ζ γr η)
      (Ioc 0 (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  intro r hr s hs hrs
  have hupper := stockOwnFoldStrengthThreshold_strictAntiOn_lossPeak_left
    hγh hθ hsc hr hs hrs
  have hlower := stockOwnFoldLowerStrengthThreshold_strictMonoOn_lossPeak_left
    hγh hθ hsc hr hs hrs
  dsimp only [stockOwnFoldThresholdGap]
  dsimp only at hupper hlower
  linarith

/-- Beyond the loss-ratio peak, the upper threshold increases and the lower
threshold decreases.  Hence their separation strictly increases. -/
theorem stockOwnFoldThresholdGap_strictMonoOn_lossPeak_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    StrictMonoOn (fun γr => stockOwnFoldThresholdGap γh ζ γr η)
      (Ici (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η))) := by
  intro r hr s hs hrs
  have hupper := stockOwnFoldStrengthThreshold_strictMonoOn_lossPeak_right
    hγh hθ hsc hr hs hrs
  have hlower := stockOwnFoldLowerStrengthThreshold_strictAntiOn_lossPeak_right
    hγh hθ hsc hr hs hrs
  dsimp only [stockOwnFoldThresholdGap]
  dsimp only at hupper hlower
  linarith

/-- The fold-threshold separation has a strict global minimum at the
loss-ratio peak on positive robot discounts.  This is the corrected
conditional law replacing any global monotonicity assertion in `γr`. -/
theorem stockOwnFoldThresholdGap_lossPeak_lt_of_ne
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hr : 0 < r)
    (hne : r ≠ lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) :
    stockOwnFoldThresholdGap γh ζ
        (lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η)) η <
      stockOwnFoldThresholdGap γh ζ r η := by
  have ht : 0 < lossPeakGamma (stockLossS γh ζ η) (stockLossC ζ η) :=
    lossPeakGamma_pos (stockLossS_pos hγh.le) (stockLossS_lt_one hγh hθ)
      (stockLossC_pos ζ η) (stockLossC_lt_one hθ) hsc
  rcases lt_or_gt_of_ne hne with hrt | htr
  · exact stockOwnFoldThresholdGap_strictAntiOn_lossPeak_left hγh hθ hsc
      ⟨hr, hrt.le⟩ ⟨ht, le_rfl⟩ hrt
  · exact stockOwnFoldThresholdGap_strictMonoOn_lossPeak_right hγh hθ hsc
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr htr.le) htr

/-! ## The fresh rational slice `γh = 8`, `ζ = η = 1` -/

/-- In the `γh = 8` unit slice the loss constants are strictly ordered. -/
theorem stockLossS_lt_stockLossC_eight_one_one :
    stockLossS 8 1 1 < stockLossC 1 1 := by
  rw [stockLossS_eight_one_one, stockLossC_one_one_eight]
  norm_num

/-- The loss-ratio peak in the `γh = 8` unit slice is exactly `2/3`. -/
theorem lossPeakGamma_eight_one_one :
    lossPeakGamma (stockLossS 8 1 1) (stockLossC 1 1) = 2 / 3 := by
  rw [stockLossS_eight_one_one, stockLossC_one_one_eight,
    lossPeakGamma_one_ninth_one_half]

/-- At every positive discount other than `2/3`, the separation is strictly
larger than its value at `2/3` in the `γh = 8` unit slice. -/
theorem stockOwnFoldThresholdGap_eight_two_thirds_lt_of_ne
    {r : ℝ} (hr : 0 < r) (hne : r ≠ 2 / 3) :
    stockOwnFoldThresholdGap 8 1 (2 / 3) 1 <
      stockOwnFoldThresholdGap 8 1 r 1 := by
  have hne' : r ≠ lossPeakGamma (stockLossS 8 1 1) (stockLossC 1 1) := by
    rwa [lossPeakGamma_eight_one_one]
  have h := stockOwnFoldThresholdGap_lossPeak_lt_of_ne
    (γh := (8 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (r := r)
    (by norm_num) (by norm_num) stockLossS_lt_stockLossC_eight_one_one hr hne'
  rwa [lossPeakGamma_eight_one_one] at h

/-- The separation is not globally monotone in the robot discount: it strictly
falls from `1/3` to the peak `2/3`. -/
theorem not_monotone_stockOwnFoldThresholdGap_gammaR_eight_one_one :
    ¬ Monotone (fun γr : ℝ => stockOwnFoldThresholdGap 8 1 γr 1) := by
  intro hmono
  have hle := hmono (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
  have hlt := stockOwnFoldThresholdGap_eight_two_thirds_lt_of_ne
    (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

/-- The separation is not globally antitone either: it strictly rises from the
peak `2/3` to `1`. -/
theorem not_antitone_stockOwnFoldThresholdGap_gammaR_eight_one_one :
    ¬ Antitone (fun γr : ℝ => stockOwnFoldThresholdGap 8 1 γr 1) := by
  intro hanti
  have hle := hanti (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hlt := stockOwnFoldThresholdGap_eight_two_thirds_lt_of_ne
    (r := (1 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

end SafeAgents.StockChain.OwnFixedPoint.FoldGapPeakAudit

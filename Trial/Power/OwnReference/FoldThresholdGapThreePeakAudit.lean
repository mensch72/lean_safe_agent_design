import Trial.Power.OwnReference.FoldThresholdGapPeakAudit
import Trial.Power.OwnReference.StockOwnExactThreshold

/-!
# The fold-threshold gap at the rational peak `γh = 3`

In the unit slice `γh = 3`, `ζ = η = 1`, the loss constants are `1/4` and
`1/2`, and the loss-ratio peak is exactly `3/2`.  The general peak laws therefore
give a sharp minimum of the fold-threshold separation on positive robot
discounts.  Rational witnesses on the two sides show that neither global
monotonicity nor global antitonicity holds on this fresh slice.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldGapThreePeakAudit

open Set
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.SharperThreshold
open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGapPeakAudit

/-- The two loss constants are strictly ordered in the `γh = 3` unit slice. -/
theorem stockLossS_lt_stockLossC_three_gap_audit :
    stockLossS 3 1 1 < stockLossC 1 1 := by
  rw [stockLossS_three_one_one, stockLossC_one_one]
  norm_num

/-- The loss-ratio peak in the `γh = 3` unit slice is exactly `3/2`. -/
theorem lossPeakGamma_three_gap_audit :
    lossPeakGamma (stockLossS 3 1 1) (stockLossC 1 1) = 3 / 2 := by
  rw [stockLossS_three_one_one, stockLossC_one_one,
    lossPeakGamma_one_quarter_one_half]

/-- At every positive discount other than `3/2`, the fold-threshold separation
is strictly larger than its value at the peak. -/
theorem stockOwnFoldThresholdGap_three_three_halves_lt_of_ne
    {r : ℝ} (hr : 0 < r) (hne : r ≠ 3 / 2) :
    stockOwnFoldThresholdGap 3 1 (3 / 2) 1 <
      stockOwnFoldThresholdGap 3 1 r 1 := by
  have hne' : r ≠ lossPeakGamma (stockLossS 3 1 1) (stockLossC 1 1) := by
    rwa [lossPeakGamma_three_gap_audit]
  have h := stockOwnFoldThresholdGap_lossPeak_lt_of_ne
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ)) (r := r)
    (by norm_num) (by norm_num) stockLossS_lt_stockLossC_three_gap_audit hr hne'
  rwa [lossPeakGamma_three_gap_audit] at h

/-- Below the peak, the separation is strictly antitone on positive discounts. -/
theorem stockOwnFoldThresholdGap_three_strictAntiOn_left :
    StrictAntiOn (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1)
      (Ioc 0 (3 / 2)) := by
  have h := stockOwnFoldThresholdGap_strictAntiOn_lossPeak_left
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ))
    (by norm_num) (by norm_num) stockLossS_lt_stockLossC_three_gap_audit
  rwa [lossPeakGamma_three_gap_audit] at h

/-- Above the peak, the separation is strictly monotone. -/
theorem stockOwnFoldThresholdGap_three_strictMonoOn_right :
    StrictMonoOn (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1)
      (Ici (3 / 2)) := by
  have h := stockOwnFoldThresholdGap_strictMonoOn_lossPeak_right
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (η := (1 : ℝ))
    (by norm_num) (by norm_num) stockLossS_lt_stockLossC_three_gap_audit
  rwa [lossPeakGamma_three_gap_audit] at h

/-- The value at `3/2` is the least value attained on all positive discounts. -/
theorem stockOwnFoldThresholdGap_three_isLeast_on_positive :
    IsLeast ((fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1) '' Ioi 0)
      (stockOwnFoldThresholdGap 3 1 (3 / 2) 1) := by
  constructor
  · exact ⟨3 / 2, by norm_num, rfl⟩
  · intro y hy
    rcases hy with ⟨r, hr, rfl⟩
    by_cases hne : r = 3 / 2
    · subst r
      exact le_rfl
    · exact (stockOwnFoldThresholdGap_three_three_halves_lt_of_ne hr hne).le

/-- The separation is not globally monotone: it strictly falls from `1` to the
peak `3/2`. -/
theorem not_monotone_stockOwnFoldThresholdGap_gammaR_three_one_one :
    ¬ Monotone (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1) := by
  intro hmono
  have hle := hmono (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  have hlt := stockOwnFoldThresholdGap_three_three_halves_lt_of_ne
    (r := (1 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

/-- The separation is not globally antitone either: it strictly rises from the
peak `3/2` to `5/2`. -/
theorem not_antitone_stockOwnFoldThresholdGap_gammaR_three_one_one :
    ¬ Antitone (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1) := by
  intro hanti
  have hle := hanti (show (3 / 2 : ℝ) ≤ 5 / 2 by norm_num)
  have hlt := stockOwnFoldThresholdGap_three_three_halves_lt_of_ne
    (r := (5 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

/-- The same rational witnesses refute monotonicity even after restricting to
the physically relevant positive discounts. -/
theorem not_monotoneOn_stockOwnFoldThresholdGap_gammaR_three_one_one_positive :
    ¬ MonotoneOn (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1) (Ioi 0) := by
  intro hmono
  have hle := hmono (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (3 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  have hlt := stockOwnFoldThresholdGap_three_three_halves_lt_of_ne
    (r := (1 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

/-- Antitonicity also fails on the positive-discount domain. -/
theorem not_antitoneOn_stockOwnFoldThresholdGap_gammaR_three_one_one_positive :
    ¬ AntitoneOn (fun γr : ℝ => stockOwnFoldThresholdGap 3 1 γr 1) (Ioi 0) := by
  intro hanti
  have hle := hanti (show (3 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (5 / 2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  have hlt := stockOwnFoldThresholdGap_three_three_halves_lt_of_ne
    (r := (5 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hle
  linarith

end SafeAgents.StockChain.OwnFixedPoint.FoldGapThreePeakAudit

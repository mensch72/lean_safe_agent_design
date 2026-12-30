import Trial.Power.OwnReference.StockOwnFoldExistence

/-!
# Local normal form of the own-reference fold quadratic

The discriminant is a quadratic in the strength `β`.  Above its larger root,
completion of the square gives an exact vertex-plus-square-root normal form for
the two derivative roots.  This file makes that normal form explicit and derives
quantitative square-root bounds and one-sided limits at the threshold.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open scoped Topology

variable {γh ζ γr η β x y δ : ℝ}

/-- The smaller strength at which the fold discriminant vanishes. -/
noncomputable def stockOwnFoldLowerStrengthThreshold (γh ζ γr η : ℝ) : ℝ :=
  Real.log 2 * (Real.sqrt (stockUseLoss γh ζ γr η) -
    Real.sqrt (stockHoldLoss γh ζ γr η)) /
      (Real.sqrt (stockUseLoss γh ζ γr η) + Real.sqrt (stockHoldLoss γh ζ γr η))

/-- The distance between the two zero-discriminant strengths. -/
noncomputable def stockOwnFoldThresholdGap (γh ζ γr η : ℝ) : ℝ :=
  stockOwnFoldStrengthThreshold γh ζ γr η -
    stockOwnFoldLowerStrengthThreshold γh ζ γr η

/-- The displacement of either derivative root from the moving quadratic vertex. -/
noncomputable def stockOwnFoldRootOffset (γh ζ γr η β : ℝ) : ℝ :=
  Real.sqrt (β - stockOwnFoldStrengthThreshold γh ζ γr η) *
    Real.sqrt (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η) / (2 * β)

/-- The lower zero-discriminant strength is positive in the nondegenerate regime. -/
lemma stockOwnFoldLowerStrengthThreshold_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  unfold stockOwnFoldLowerStrengthThreshold
  exact div_pos (mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr hst)) (add_pos ht hs)

/-- The lower zero-discriminant strength lies below `log 2`. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_log_two
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η < Real.log 2 := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldLowerStrengthThreshold
  apply (div_lt_iff₀ (add_pos ht hs)).2
  nlinarith [mul_pos hlog hs]

/-- The upper zero-discriminant strength lies above `log 2`. -/
lemma log_two_lt_stockOwnFoldStrengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    Real.log 2 < stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnFoldStrengthThreshold
  apply (lt_div_iff₀ (sub_pos.mpr hst)).2
  nlinarith [mul_pos hlog hs]

/-- The two zero-discriminant strengths are strictly ordered. -/
lemma stockOwnFoldLowerStrengthThreshold_lt_upper
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr η <
      stockOwnFoldStrengthThreshold γh ζ γr η :=
  (stockOwnFoldLowerStrengthThreshold_lt_log_two hγh hθ hγr).trans
    (log_two_lt_stockOwnFoldStrengthThreshold hγh hθ hγr)

/-- The threshold gap is positive. -/
lemma stockOwnFoldThresholdGap_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    0 < stockOwnFoldThresholdGap γh ζ γr η :=
  sub_pos.mpr (stockOwnFoldLowerStrengthThreshold_lt_upper hγh hθ hγr)

/-- The threshold gap is at most the upper threshold. -/
lemma stockOwnFoldThresholdGap_le_upper
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    stockOwnFoldThresholdGap γh ζ γr η ≤
      stockOwnFoldStrengthThreshold γh ζ γr η := by
  have h := stockOwnFoldLowerStrengthThreshold_pos hγh hθ hγr
  unfold stockOwnFoldThresholdGap
  linarith

/-- Above the lower threshold, the discriminant factors into the two linear
strength factors, with the squared loss gap as leading coefficient. -/
lemma stockOwnFoldDiscriminant_eq_threshold_factors
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) (β : ℝ) :
    stockOwnFoldDiscriminant γh ζ γr η β =
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 *
        ((β - stockOwnFoldStrengthThreshold γh ζ γr η) *
          (β - stockOwnFoldLowerStrengthThreshold γh ζ γr η)) := by
  have hH : 0 < stockHoldLoss γh ζ γr η := stockHoldLoss_pos hγh.le hγr.le
  have hU : 0 < stockUseLoss γh ζ γr η := stockUseLoss_pos hγh.le hγr.le
  have hHU : stockHoldLoss γh ζ γr η < stockUseLoss γh ζ γr η :=
    stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hs : 0 < Real.sqrt (stockHoldLoss γh ζ γr η) := Real.sqrt_pos.mpr hH
  have ht : 0 < Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_pos.mpr hU
  have hst : Real.sqrt (stockHoldLoss γh ζ γr η) <
      Real.sqrt (stockUseLoss γh ζ γr η) := Real.sqrt_lt_sqrt hH.le hHU
  have hs_sq : Real.sqrt (stockHoldLoss γh ζ γr η) ^ 2 =
      stockHoldLoss γh ζ γr η := Real.sq_sqrt hH.le
  have ht_sq : Real.sqrt (stockUseLoss γh ζ γr η) ^ 2 =
      stockUseLoss γh ζ γr η := Real.sq_sqrt hU.le
  have hfac := stockOwnFold_threshold_factorization
    (L := Real.log 2) (β := β) hs_sq ht_sq
    (add_pos ht hs).ne' (sub_pos.mpr hst).ne'
  rw [stockOwnFoldDiscriminant_eq_factor, hfac]
  simp only [stockOwnFoldStrengthThreshold, stockOwnFoldLowerStrengthThreshold]
  ring

end SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm

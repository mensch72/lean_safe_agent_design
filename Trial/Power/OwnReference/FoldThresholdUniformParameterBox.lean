import Trial.Power.OwnReference.StockOwnFoldThresholdUniformBoxThirdOrder

/-!
# Uniform second-order fold bounds on a parameter box

The merged uniform estimates are stated for a box of loss ratios.  Here the
box is instead a box of the two negative powers `S` and `c`, at fixed positive
robot discount `r`.  The endpoint ratios supplied by `foldLossRatio_mem_box`
give one second-order constant for the whole parameter box.  The error forms
also eliminate the ratio error, using the joint Lipschitz estimate for
`foldLossRatio`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Set
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

/-- **Lower Möbius second-order bound on a negative-power parameter box.**
The constant depends only on the two endpoint ratios, not on the interior
parameter pair. -/
theorem abs_foldLowerMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldLowerMobius L (foldLossRatio S c r) -
      foldLowerMobius L (foldLossRatio S₀ c₀ r) +
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 + Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2)| ≤
      foldLowerSecondOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (foldLossRatio S c r - foldLossRatio S₀ c₀ r) ^ 2 := by
  refine abs_foldLowerMobius_secondOrder_remainder_le_uniform_box
    (L := L) hqmin ?_ ?_
  · exact foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  · exact foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi

/-- **Upper Möbius two-sided second-order bound on a negative-power
parameter box.**  No ordering between the two interior parameter pairs is
needed. -/
theorem abs_foldUpperMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_twoSided
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hqmax1 : foldLossRatio Smax cmax r < 1)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldUpperMobius L (foldLossRatio S c r) -
      foldUpperMobius L (foldLossRatio S₀ c₀ r) -
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 - Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2)| ≤
      foldUpperTwoSidedSecondOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (foldLossRatio S c r - foldLossRatio S₀ c₀ r) ^ 2 := by
  refine abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided
    (L := L) hqmin hqmax1 ?_ ?_
  · exact foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  · exact foldLossRatio_mem_box hSmin hcmax1 hr hS₀lo hS₀hi hc₀lo hc₀hi

/-- **Lower second-order rate directly in the parameter errors.**  On a
physical nonnegative power box, the ratio error is eliminated in favour of
`|S - S₀| / r + (r / (1 + r)) * |c - c₀|`. -/
theorem abs_foldLowerMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_of_error
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldLowerMobius L (foldLossRatio S c r) -
      foldLowerMobius L (foldLossRatio S₀ c₀ r) +
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 + Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2)| ≤
      foldLowerSecondOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (|S - S₀| / r + (r / (1 + r)) * |c - c₀|) ^ 2 := by
  refine (abs_foldLowerMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box
    (L := L) hSmin hcmax1 hr hqmin hSlo hShi hclo hchi
    hS₀lo hS₀hi hc₀lo hc₀hi).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (foldLowerSecondOrderBoxConst_nonneg (L := L) hqmin)
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      |S - S₀| / r + (r / (1 + r)) * |c - c₀| :=
    abs_foldLossRatio_sub_le (hSmin.trans hSlo) (hSmin.trans hS₀lo)
      (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  rw [← sq_abs (foldLossRatio S c r - foldLossRatio S₀ c₀ r)]
  simpa only [pow_two] using
    (mul_self_le_mul_self
      (abs_nonneg (foldLossRatio S c r - foldLossRatio S₀ c₀ r)) hδ)

/-- **Upper two-sided second-order rate directly in the parameter errors.**
The same explicit parameter-error bound works throughout the box, with the
uniform two-sided upper-Möbius constant. -/
theorem abs_foldUpperMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_twoSided_of_error
    {L S S₀ c c₀ r Smin Smax cmin cmax : ℝ}
    (hSmin : 0 ≤ Smin) (hcmin : 0 ≤ cmin) (hcmax1 : cmax < 1) (hr : 0 < r)
    (hqmin : 0 < foldLossRatio Smin cmin r)
    (hqmax1 : foldLossRatio Smax cmax r < 1)
    (hSlo : Smin ≤ S) (hShi : S ≤ Smax)
    (hclo : cmin ≤ c) (hchi : c ≤ cmax)
    (hS₀lo : Smin ≤ S₀) (hS₀hi : S₀ ≤ Smax)
    (hc₀lo : cmin ≤ c₀) (hc₀hi : c₀ ≤ cmax) :
    |foldUpperMobius L (foldLossRatio S c r) -
      foldUpperMobius L (foldLossRatio S₀ c₀ r) -
      L * (foldLossRatio S c r - foldLossRatio S₀ c₀ r) /
        (Real.sqrt (foldLossRatio S₀ c₀ r) *
          (1 - Real.sqrt (foldLossRatio S₀ c₀ r)) ^ 2)| ≤
      foldUpperTwoSidedSecondOrderBoxConst L
        (foldLossRatio Smin cmin r) (foldLossRatio Smax cmax r) *
        (|S - S₀| / r + (r / (1 + r)) * |c - c₀|) ^ 2 := by
  have hq := foldLossRatio_mem_box hSmin hcmax1 hr hSlo hShi hclo hchi
  have hbox : foldLossRatio Smin cmin r ≤ foldLossRatio Smax cmax r :=
    hq.1.trans hq.2
  refine (abs_foldUpperMobius_foldLossRatio_secondOrder_remainder_le_uniform_parameter_box_twoSided
    (L := L) hSmin hcmax1 hr hqmin hqmax1 hSlo hShi hclo hchi
    hS₀lo hS₀hi hc₀lo hc₀hi).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (foldUpperTwoSidedSecondOrderBoxConst_nonneg (L := L) hqmin hbox hqmax1)
  have hδ : |foldLossRatio S c r - foldLossRatio S₀ c₀ r| ≤
      |S - S₀| / r + (r / (1 + r)) * |c - c₀| :=
    abs_foldLossRatio_sub_le (hSmin.trans hSlo) (hSmin.trans hS₀lo)
      (hcmin.trans hclo) (hchi.trans_lt hcmax1) hr
  rw [← sq_abs (foldLossRatio S c r - foldLossRatio S₀ c₀ r)]
  simpa only [pow_two] using
    (mul_self_le_mul_self
      (abs_nonneg (foldLossRatio S c r - foldLossRatio S₀ c₀ r)) hδ)

/-- **Transport of the uniform lower second-order bound to the stock fold
threshold.**  Both parameter tuples may vary independently; only their loss
ratios need to lie in the common box. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_secondOrder_remainder_le_uniform_box
    {γh ζ γr η γh₀ ζ₀ γr₀ η₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin)
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hH₀ : 0 ≤ stockHoldLoss γh₀ ζ₀ γr₀ η₀)
    (hU₀ : 0 < stockUseLoss γh₀ ζ₀ γr₀ η₀)
    (hq : stockOwnLossRatio γh ζ γr η ∈ Icc qmin qmax)
    (hq₀ : stockOwnLossRatio γh₀ ζ₀ γr₀ η₀ ∈ Icc qmin qmax) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      stockOwnFoldLowerStrengthThreshold γh₀ ζ₀ γr₀ η₀ +
      Real.log 2 *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) /
        (Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) *
          (1 + Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 2)| ≤
      foldLowerSecondOrderBoxConst (Real.log 2) qmin qmax *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 2 := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius hH hU,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius hH₀ hU₀]
  exact abs_foldLowerMobius_secondOrder_remainder_le_uniform_box hqmin hq hq₀

/-- **Transport of the two-sided uniform upper second-order bound to the
stock fold threshold.**  The constant is independent of both base parameter
tuples once their ratios lie in the box. -/
theorem abs_stockOwnFoldStrengthThreshold_secondOrder_remainder_le_uniform_box_twoSided
    {γh ζ γr η γh₀ ζ₀ γr₀ η₀ qmin qmax : ℝ}
    (hqmin : 0 < qmin) (hqmax1 : qmax < 1)
    (hH : 0 ≤ stockHoldLoss γh ζ γr η)
    (hU : 0 < stockUseLoss γh ζ γr η)
    (hH₀ : 0 ≤ stockHoldLoss γh₀ ζ₀ γr₀ η₀)
    (hU₀ : 0 < stockUseLoss γh₀ ζ₀ γr₀ η₀)
    (hq : stockOwnLossRatio γh ζ γr η ∈ Icc qmin qmax)
    (hq₀ : stockOwnLossRatio γh₀ ζ₀ γr₀ η₀ ∈ Icc qmin qmax) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      stockOwnFoldStrengthThreshold γh₀ ζ₀ γr₀ η₀ -
      Real.log 2 *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) /
        (Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) *
          (1 - Real.sqrt (stockOwnLossRatio γh₀ ζ₀ γr₀ η₀)) ^ 2)| ≤
      foldUpperTwoSidedSecondOrderBoxConst (Real.log 2) qmin qmax *
        (stockOwnLossRatio γh ζ γr η - stockOwnLossRatio γh₀ ζ₀ γr₀ η₀) ^ 2 := by
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius hH hU,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius hH₀ hU₀]
  exact abs_foldUpperMobius_secondOrder_remainder_le_uniform_box_twoSided
    hqmin hqmax1 hq hq₀

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

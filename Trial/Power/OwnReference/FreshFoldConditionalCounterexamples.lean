import Trial.Power.OwnReference.StockOwnFoldThresholdRates
import Trial.Power.OwnReference.LossRatioEqualityRefinements
import Trial.Power.OwnReference.FoldEqualityRefinements
import Trial.Power.OwnReference.StockOwnGammaRSmallStrength

/-!
# Fresh conditional laws and rational counterexamples in fold-threshold dynamics

The merged conditional comparison laws for the own-reference fold thresholds
assume `stockLossC ≤ stockLossS` to obtain strict monotonicity in `γr`.  This
file isolates what survives without that hypothesis.  On the one hand, the
upper and lower fold thresholds are, without any condition on the two losses,
strictly monotone functions of the pure-loss ratio `stockHoldLoss / stockUseLoss`
(equivalently of the relative loss gap), so equality and strict comparison of
thresholds are characterised by equality and strict comparison of that ratio.
On the other hand, the fresh rational slice `(γh, ζ, η) = (3, 1, 2)` violates
`stockLossC ≤ stockLossS` and furnishes explicit rational counterexamples:
distinct discounts `3/4` and `1` have the same loss ratio `2/11` and hence the
same upper and lower fold thresholds, while `1/2`, `3/4`, `1` and `2` show that
the thresholds are monotone in neither direction in `γr`.

A second over-strong conditional law is the implication from positivity of the
fold discriminant to comparison of the strength with `log 2`.  A middle fold
does require `log 2 < β`, but positivity of the discriminant alone does not.
At the same slice we give rational witnesses `β = 1/10` (positive discriminant
below `log 2`) and `β = 1` (negative discriminant above `log 2`), and prove
the corrected conditional laws: above `log 2` positivity of the discriminant
is equivalent to being above the upper threshold, and below `log 2` it is
equivalent to being below the lower threshold.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.FoldEqualityRefinements
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice

/-! ## Unconditional ratio characterisations of the two Möbius thresholds -/

/-- The upper Möbius expression `L (1 + √q) / (1 - √q)` is strictly increasing
in `q` on `[0, 1)`. -/
lemma foldUpperMobius_lt_iff {L q1 q2 : ℝ} (hL : 0 < L)
    (hq1 : 0 ≤ q1) (hq1' : q1 < 1) (hq2 : 0 ≤ q2) (hq2' : q2 < 1) :
    L * (1 + Real.sqrt q1) / (1 - Real.sqrt q1) <
        L * (1 + Real.sqrt q2) / (1 - Real.sqrt q2) ↔
      q1 < q2 := by
  have hs1 : Real.sqrt q1 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1')
  have hs2 : Real.sqrt q2 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq2')
  have hd1 : 0 < 1 - Real.sqrt q1 := sub_pos.mpr hs1
  have hd2 : 0 < 1 - Real.sqrt q2 := sub_pos.mpr hs2
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcross :
      L * (1 + Real.sqrt q2) * (1 - Real.sqrt q1) -
          L * (1 + Real.sqrt q1) * (1 - Real.sqrt q2) =
        2 * L * (Real.sqrt q2 - Real.sqrt q1) := by ring
  constructor
  · intro h
    have hpos : 0 < 2 * L * (Real.sqrt q2 - Real.sqrt q1) := by
      rw [← hcross]
      linarith
    have hpos' : 0 < (Real.sqrt q2 - Real.sqrt q1) * (2 * L) := by
      rwa [mul_comm]
    have hsub : 0 < Real.sqrt q2 - Real.sqrt q1 :=
      pos_of_mul_pos_left hpos' (by positivity : (0 : ℝ) ≤ 2 * L)
    exact (Real.sqrt_lt_sqrt_iff hq1).1 (by linarith)
  · intro hq
    have hs : Real.sqrt q1 < Real.sqrt q2 := (Real.sqrt_lt_sqrt_iff hq1).2 hq
    have hpos : 0 < 2 * L * (Real.sqrt q2 - Real.sqrt q1) := by
      have hdiff : 0 < Real.sqrt q2 - Real.sqrt q1 := sub_pos.mpr hs
      positivity
    rw [← sub_pos, hcross]
    exact hpos

/-- The upper Möbius expression is injective on `[0, 1)`. -/
lemma foldUpperMobius_eq_iff {L q1 q2 : ℝ} (hL : 0 < L)
    (hq1 : 0 ≤ q1) (hq1' : q1 < 1) (hq2 : 0 ≤ q2) (hq2' : q2 < 1) :
    L * (1 + Real.sqrt q1) / (1 - Real.sqrt q1) =
        L * (1 + Real.sqrt q2) / (1 - Real.sqrt q2) ↔
      q1 = q2 := by
  have hs1 : Real.sqrt q1 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1')
  have hs2 : Real.sqrt q2 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq2')
  have hd1 : 0 < 1 - Real.sqrt q1 := sub_pos.mpr hs1
  have hd2 : 0 < 1 - Real.sqrt q2 := sub_pos.mpr hs2
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  have hcross :
      L * (1 + Real.sqrt q2) * (1 - Real.sqrt q1) -
          L * (1 + Real.sqrt q1) * (1 - Real.sqrt q2) =
        2 * L * (Real.sqrt q2 - Real.sqrt q1) := by ring
  constructor
  · intro h
    have hzero : 2 * L * (Real.sqrt q2 - Real.sqrt q1) = 0 := by
      rw [← hcross]
      linarith
    have hsub : Real.sqrt q2 - Real.sqrt q1 = 0 := by
      rcases mul_eq_zero.mp hzero with h2L | hdiff
      · exact absurd h2L (by positivity)
      · exact hdiff
    have hs : Real.sqrt q1 = Real.sqrt q2 := by linarith
    calc
      q1 = (Real.sqrt q1) ^ 2 := (Real.sq_sqrt hq1).symm
      _ = (Real.sqrt q2) ^ 2 := by rw [hs]
      _ = q2 := Real.sq_sqrt hq2
  · intro h
    subst h
    ring

/-- The lower Möbius expression `L (1 - √q) / (1 + √q)` is strictly decreasing
in `q` on `[0, 1)`. -/
lemma foldLowerMobius_lt_iff {L q1 q2 : ℝ} (hL : 0 < L)
    (hq1 : 0 ≤ q1) (hq1' : q1 < 1) (hq2 : 0 ≤ q2) (hq2' : q2 < 1) :
    L * (1 - Real.sqrt q1) / (1 + Real.sqrt q1) <
        L * (1 - Real.sqrt q2) / (1 + Real.sqrt q2) ↔
      q2 < q1 := by
  have hs1 : Real.sqrt q1 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1')
  have hs2 : Real.sqrt q2 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq2')
  have hd1 : 0 < 1 + Real.sqrt q1 := by positivity
  have hd2 : 0 < 1 + Real.sqrt q2 := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcross :
      L * (1 - Real.sqrt q2) * (1 + Real.sqrt q1) -
          L * (1 - Real.sqrt q1) * (1 + Real.sqrt q2) =
        2 * L * (Real.sqrt q1 - Real.sqrt q2) := by ring
  constructor
  · intro h
    have hpos : 0 < 2 * L * (Real.sqrt q1 - Real.sqrt q2) := by
      rw [← hcross]
      linarith
    have hpos' : 0 < (Real.sqrt q1 - Real.sqrt q2) * (2 * L) := by
      rwa [mul_comm]
    have hsub : 0 < Real.sqrt q1 - Real.sqrt q2 :=
      pos_of_mul_pos_left hpos' (by positivity : (0 : ℝ) ≤ 2 * L)
    exact (Real.sqrt_lt_sqrt_iff hq2).1 (by linarith)
  · intro hq
    have hs : Real.sqrt q2 < Real.sqrt q1 := (Real.sqrt_lt_sqrt_iff hq2).2 hq
    have hpos : 0 < 2 * L * (Real.sqrt q1 - Real.sqrt q2) := by
      have hdiff : 0 < Real.sqrt q1 - Real.sqrt q2 := sub_pos.mpr hs
      positivity
    rw [← sub_pos, hcross]
    exact hpos

/-- The lower Möbius expression is injective on `[0, 1)`. -/
lemma foldLowerMobius_eq_iff {L q1 q2 : ℝ} (hL : 0 < L)
    (hq1 : 0 ≤ q1) (hq1' : q1 < 1) (hq2 : 0 ≤ q2) (hq2' : q2 < 1) :
    L * (1 - Real.sqrt q1) / (1 + Real.sqrt q1) =
        L * (1 - Real.sqrt q2) / (1 + Real.sqrt q2) ↔
      q1 = q2 := by
  have hs1 : Real.sqrt q1 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1')
  have hs2 : Real.sqrt q2 < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq2')
  have hd1 : 0 < 1 + Real.sqrt q1 := by positivity
  have hd2 : 0 < 1 + Real.sqrt q2 := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  have hcross :
      L * (1 - Real.sqrt q2) * (1 + Real.sqrt q1) -
          L * (1 - Real.sqrt q1) * (1 + Real.sqrt q2) =
        2 * L * (Real.sqrt q1 - Real.sqrt q2) := by ring
  constructor
  · intro h
    have hzero : 2 * L * (Real.sqrt q1 - Real.sqrt q2) = 0 := by
      rw [← hcross]
      linarith
    have hsub : Real.sqrt q1 - Real.sqrt q2 = 0 := by
      rcases mul_eq_zero.mp hzero with h2L | hdiff
      · exact absurd h2L (by positivity)
      · exact hdiff
    have hs : Real.sqrt q1 = Real.sqrt q2 := by linarith
    calc
      q1 = (Real.sqrt q1) ^ 2 := (Real.sq_sqrt hq1).symm
      _ = (Real.sqrt q2) ^ 2 := by rw [hs]
      _ = q2 := Real.sq_sqrt hq2
  · intro h
    subst h
    ring

/-- Without any condition on the two losses, equality of the upper fold
thresholds is equivalent to equality of the pure-loss ratios `H / U`. -/
theorem stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂) :
    stockOwnFoldStrengthThreshold γh ζ γr₁ η =
        stockOwnFoldStrengthThreshold γh ζ γr₂ η ↔
      stockOwnLossRatio γh ζ γr₁ η =
        stockOwnLossRatio γh ζ γr₂ η := by
  have hH₁ : 0 ≤ stockHoldLoss γh ζ γr₁ η :=
    (stockHoldLoss_pos hγh.le hγr₁.le).le
  have hU₁ : 0 < stockUseLoss γh ζ γr₁ η :=
    stockUseLoss_pos hγh.le hγr₁.le
  have hH₂ : 0 ≤ stockHoldLoss γh ζ γr₂ η :=
    (stockHoldLoss_pos hγh.le hγr₂.le).le
  have hU₂ : 0 < stockUseLoss γh ζ γr₂ η :=
    stockUseLoss_pos hγh.le hγr₂.le
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldStrengthThreshold_eq_lossRatio hH₂ hU₂]
  apply foldUpperMobius_eq_iff (Real.log_pos (by norm_num))
  · exact div_nonneg hH₁ hU₁.le
  · exact (div_lt_one hU₁).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₁)
  · exact div_nonneg hH₂ hU₂.le
  · exact (div_lt_one hU₂).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₂)

/-- Without any condition on the two losses, strict comparison of the upper
fold thresholds is equivalent to strict comparison of the pure-loss ratios. -/
theorem stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂) :
    stockOwnFoldStrengthThreshold γh ζ γr₁ η <
        stockOwnFoldStrengthThreshold γh ζ γr₂ η ↔
      stockOwnLossRatio γh ζ γr₁ η <
        stockOwnLossRatio γh ζ γr₂ η := by
  have hH₁ : 0 ≤ stockHoldLoss γh ζ γr₁ η :=
    (stockHoldLoss_pos hγh.le hγr₁.le).le
  have hU₁ : 0 < stockUseLoss γh ζ γr₁ η :=
    stockUseLoss_pos hγh.le hγr₁.le
  have hH₂ : 0 ≤ stockHoldLoss γh ζ γr₂ η :=
    (stockHoldLoss_pos hγh.le hγr₂.le).le
  have hU₂ : 0 < stockUseLoss γh ζ γr₂ η :=
    stockUseLoss_pos hγh.le hγr₂.le
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldStrengthThreshold_eq_lossRatio hH₂ hU₂]
  apply foldUpperMobius_lt_iff (Real.log_pos (by norm_num))
  · exact div_nonneg hH₁ hU₁.le
  · exact (div_lt_one hU₁).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₁)
  · exact div_nonneg hH₂ hU₂.le
  · exact (div_lt_one hU₂).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₂)

/-- Equality of the lower fold thresholds is equivalent to equality of the
pure-loss ratios, with no condition on `stockLossC` and `stockLossS`. -/
theorem stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η =
        stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η ↔
      stockOwnLossRatio γh ζ γr₁ η =
        stockOwnLossRatio γh ζ γr₂ η := by
  have hH₁ : 0 ≤ stockHoldLoss γh ζ γr₁ η :=
    (stockHoldLoss_pos hγh.le hγr₁.le).le
  have hU₁ : 0 < stockUseLoss γh ζ γr₁ η :=
    stockUseLoss_pos hγh.le hγr₁.le
  have hH₂ : 0 ≤ stockHoldLoss γh ζ γr₂ η :=
    (stockHoldLoss_pos hγh.le hγr₂.le).le
  have hU₂ : 0 < stockUseLoss γh ζ γr₂ η :=
    stockUseLoss_pos hγh.le hγr₂.le
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₂ hU₂]
  apply foldLowerMobius_eq_iff (Real.log_pos (by norm_num))
  · exact div_nonneg hH₁ hU₁.le
  · exact (div_lt_one hU₁).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₁)
  · exact div_nonneg hH₂ hU₂.le
  · exact (div_lt_one hU₂).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₂)

/-- Strict comparison of the lower fold thresholds reverses strict comparison
of the pure-loss ratios, with no condition on `stockLossC` and `stockLossS`. -/
theorem stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    {γh ζ γr₁ γr₂ η : ℝ}
    (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr₁ : 0 < γr₁) (hγr₂ : 0 < γr₂) :
    stockOwnFoldLowerStrengthThreshold γh ζ γr₁ η <
        stockOwnFoldLowerStrengthThreshold γh ζ γr₂ η ↔
      stockOwnLossRatio γh ζ γr₂ η <
        stockOwnLossRatio γh ζ γr₁ η := by
  have hH₁ : 0 ≤ stockHoldLoss γh ζ γr₁ η :=
    (stockHoldLoss_pos hγh.le hγr₁.le).le
  have hU₁ : 0 < stockUseLoss γh ζ γr₁ η :=
    stockUseLoss_pos hγh.le hγr₁.le
  have hH₂ : 0 ≤ stockHoldLoss γh ζ γr₂ η :=
    (stockHoldLoss_pos hγh.le hγr₂.le).le
  have hU₂ : 0 < stockUseLoss γh ζ γr₂ η :=
    stockUseLoss_pos hγh.le hγr₂.le
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₁ hU₁,
    stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH₂ hU₂]
  apply foldLowerMobius_lt_iff (Real.log_pos (by norm_num))
  · exact div_nonneg hH₁ hU₁.le
  · exact (div_lt_one hU₁).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₁)
  · exact div_nonneg hH₂ hU₂.le
  · exact (div_lt_one hU₂).2 (stockHoldLoss_lt_stockUseLoss hγh hθ hγr₂)

/-! ## The fresh rational slice `(γh, ζ, η) = (3, 1, 2)` -/

lemma stockLossC_one_two : stockLossC 1 2 = 1 / 4 := by
  norm_num [stockLossC, Real.rpow_neg_one]

lemma stockLossS_three_one_two : stockLossS 3 1 2 = 1 / 16 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- At the fresh slice `(3, 1, 2)` the hypothesis `stockLossC ≤ stockLossS` of
the merged conditional comparison law fails. -/
theorem not_stockLossC_le_stockLossS_three_one_two :
    ¬ stockLossC 1 2 ≤ stockLossS 3 1 2 := by
  rw [stockLossC_one_two, stockLossS_three_one_two]
  norm_num

lemma stockHoldLoss_three_one_gammaR_one_eta_two :
    stockHoldLoss 3 1 1 2 = 3 / 8 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockUseLoss_three_one_gammaR_one_eta_two :
    stockUseLoss 3 1 1 2 = 33 / 16 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockHoldLoss_three_one_gammaR_three_quarters_eta_two :
    stockHoldLoss 3 1 (3 / 4) 2 = 1 / 4 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockUseLoss_three_one_gammaR_three_quarters_eta_two :
    stockUseLoss 3 1 (3 / 4) 2 = 11 / 8 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockHoldLoss_three_one_gammaR_half_eta_two :
    stockHoldLoss 3 1 (1 / 2) 2 = 5 / 32 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockUseLoss_three_one_gammaR_half_eta_two :
    stockUseLoss 3 1 (1 / 2) 2 = 13 / 16 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockHoldLoss_three_one_gammaR_two_eta_two :
    stockHoldLoss 3 1 2 2 = 19 / 16 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockUseLoss_three_one_gammaR_two_eta_two :
    stockUseLoss 3 1 2 2 = 97 / 16 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

lemma stockOwnLossRatio_three_one_gammaR_one_eta_two :
    stockOwnLossRatio 3 1 1 2 = 2 / 11 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_gammaR_one_eta_two,
    stockUseLoss_three_one_gammaR_one_eta_two]
  norm_num

lemma stockOwnLossRatio_three_one_gammaR_three_quarters_eta_two :
    stockOwnLossRatio 3 1 (3 / 4) 2 = 2 / 11 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_gammaR_three_quarters_eta_two,
    stockUseLoss_three_one_gammaR_three_quarters_eta_two]
  norm_num

lemma stockOwnLossRatio_three_one_gammaR_half_eta_two :
    stockOwnLossRatio 3 1 (1 / 2) 2 = 5 / 26 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_gammaR_half_eta_two,
    stockUseLoss_three_one_gammaR_half_eta_two]
  norm_num

lemma stockOwnLossRatio_three_one_gammaR_two_eta_two :
    stockOwnLossRatio 3 1 2 2 = 19 / 97 := by
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_gammaR_two_eta_two,
    stockUseLoss_three_one_gammaR_two_eta_two]
  norm_num

lemma sqrt_two_elevenths : Real.sqrt (2 / 11 : ℝ) = Real.sqrt 22 / 11 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
  norm_num

/-- Exact radical value of the upper fold threshold on the fresh slice. -/
theorem stockOwnFoldStrengthThreshold_three_one_one_two_value :
    stockOwnFoldStrengthThreshold 3 1 1 2 =
      Real.log 2 * (13 + 2 * Real.sqrt 22) / 9 := by
  have hH : 0 ≤ stockHoldLoss 3 1 1 2 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 1 2 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_gammaR_one_eta_two]
  have hs : Real.sqrt 22 < 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : (1 : ℝ) - Real.sqrt 22 / 11 ≠ 0 := by
    have : Real.sqrt 22 / 11 < 1 := (div_lt_one (by norm_num)).2 hs
    linarith
  have h22 : (Real.sqrt 22) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hfac : (1 + Real.sqrt (2 / 11 : ℝ)) / (1 - Real.sqrt (2 / 11)) =
      (13 + 2 * Real.sqrt 22) / 9 := by
    rw [sqrt_two_elevenths]
    field_simp [hden]
    nlinarith [h22]
  calc
    Real.log 2 * (1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11)) =
        Real.log 2 * ((1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11))) := by ring
    _ = Real.log 2 * ((13 + 2 * Real.sqrt 22) / 9) := by rw [hfac]
    _ = Real.log 2 * (13 + 2 * Real.sqrt 22) / 9 := by ring

/-- Exact radical value of the lower fold threshold on the fresh slice. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_one_two_value :
    stockOwnFoldLowerStrengthThreshold 3 1 1 2 =
      Real.log 2 * (13 - 2 * Real.sqrt 22) / 9 := by
  have hH : 0 ≤ stockHoldLoss 3 1 1 2 :=
    (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 1 2 :=
    stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_gammaR_one_eta_two]
  have hs : Real.sqrt 22 < 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : (1 : ℝ) + Real.sqrt 22 / 11 ≠ 0 := by positivity
  have h22 : (Real.sqrt 22) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hfac : (1 - Real.sqrt (2 / 11 : ℝ)) / (1 + Real.sqrt (2 / 11)) =
      (13 - 2 * Real.sqrt 22) / 9 := by
    rw [sqrt_two_elevenths]
    field_simp [hden]
    nlinarith [h22]
  calc
    Real.log 2 * (1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11)) =
        Real.log 2 * ((1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11))) := by ring
    _ = Real.log 2 * ((13 - 2 * Real.sqrt 22) / 9) := by rw [hfac]
    _ = Real.log 2 * (13 - 2 * Real.sqrt 22) / 9 := by ring

/-- On the fresh slice, `γr = 3/4` and `γr = 1` have equal upper fold
thresholds although they are distinct discounts. -/
theorem stockOwnFoldStrengthThreshold_three_one_one_two_eq_three_quarters :
    stockOwnFoldStrengthThreshold 3 1 1 2 =
      stockOwnFoldStrengthThreshold 3 1 (3 / 4) 2 := by
  apply (stockOwnFoldStrengthThreshold_eq_iff_ratio_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_gammaR_one_eta_two,
    stockOwnLossRatio_three_one_gammaR_three_quarters_eta_two]

/-- The same two distinct discounts give equal lower fold thresholds. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_one_two_eq_three_quarters :
    stockOwnFoldLowerStrengthThreshold 3 1 1 2 =
      stockOwnFoldLowerStrengthThreshold 3 1 (3 / 4) 2 := by
  apply (stockOwnFoldLowerStrengthThreshold_eq_iff_ratio_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [stockOwnLossRatio_three_one_gammaR_one_eta_two,
    stockOwnLossRatio_three_one_gammaR_three_quarters_eta_two]

/-- Dropping `stockLossC ≤ stockLossS` from the merged equality-iff law is
false on the fresh slice. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_eq_iff_gammaR_three_one_two :
    ¬ (∀ γr₁ γr₂ : ℝ, 0 < γr₁ → 0 < γr₂ →
      (stockOwnFoldStrengthThreshold 3 1 γr₁ 2 =
          stockOwnFoldStrengthThreshold 3 1 γr₂ 2 ↔ γr₁ = γr₂)) := by
  intro h
  have heq : (1 : ℝ) = 3 / 4 :=
    (h 1 (3 / 4) (by norm_num) (by norm_num)).1
      stockOwnFoldStrengthThreshold_three_one_one_two_eq_three_quarters
  norm_num at heq

/-- Dropping `stockLossC ≤ stockLossS` also refutes strict antitonicity in
`γr`: `3/4 < 1` but the two upper thresholds coincide. -/
theorem not_unconditional_stockOwnFoldStrengthThreshold_strictAnti_gammaR_three_one_two :
    ¬ (∀ γr₁ γr₂ : ℝ, 0 < γr₁ → γr₁ < γr₂ →
      stockOwnFoldStrengthThreshold 3 1 γr₂ 2 <
        stockOwnFoldStrengthThreshold 3 1 γr₁ 2) := by
  intro h
  have hlt := h (3 / 4) 1 (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_three_one_one_two_eq_three_quarters] at hlt
  exact (lt_irrefl _ hlt)

/-- The upper fold threshold is strictly larger at `γr = 1/2` than at
`γr = 3/4`, because `5/26 > 2/11`. -/
theorem stockOwnFoldStrengthThreshold_three_one_half_two_gt_three_quarters :
    stockOwnFoldStrengthThreshold 3 1 (3 / 4) 2 <
      stockOwnFoldStrengthThreshold 3 1 (1 / 2) 2 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_gammaR_half_eta_two,
    stockOwnLossRatio_three_one_gammaR_three_quarters_eta_two]
  norm_num

/-- The upper fold threshold is strictly larger at `γr = 2` than at
`γr = 1`, because `19/97 > 2/11`. -/
theorem stockOwnFoldStrengthThreshold_three_one_one_two_lt_two :
    stockOwnFoldStrengthThreshold 3 1 1 2 <
      stockOwnFoldStrengthThreshold 3 1 2 2 := by
  rw [stockOwnFoldStrengthThreshold_lt_iff_ratio_lt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_gammaR_one_eta_two,
    stockOwnLossRatio_three_one_gammaR_two_eta_two]
  norm_num

/-- On the fresh slice the upper fold threshold is not monotone in `γr`. -/
theorem not_monotone_stockOwnFoldStrengthThreshold_gammaR_three_one_two :
    ¬ Monotone (fun γr : ℝ => stockOwnFoldStrengthThreshold 3 1 γr 2) := by
  intro hmono
  have hle := hmono (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_three_one_half_two_gt_three_quarters) hle

/-- On the fresh slice the upper fold threshold is not antitone in `γr`. -/
theorem not_antitone_stockOwnFoldStrengthThreshold_gammaR_three_one_two :
    ¬ Antitone (fun γr : ℝ => stockOwnFoldStrengthThreshold 3 1 γr 2) := by
  intro hanti
  have hle := hanti (show (3 / 4 : ℝ) ≤ 2 by norm_num)
  dsimp only at hle
  rw [← stockOwnFoldStrengthThreshold_three_one_one_two_eq_three_quarters] at hle
  exact (not_le_of_gt stockOwnFoldStrengthThreshold_three_one_one_two_lt_two) hle

/-- Dropping `stockLossC ≤ stockLossS` also refutes the unconditional
equality-iff law for the lower fold threshold. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_eq_iff_gammaR_three_one_two :
    ¬ (∀ γr₁ γr₂ : ℝ, 0 < γr₁ → 0 < γr₂ →
      (stockOwnFoldLowerStrengthThreshold 3 1 γr₁ 2 =
          stockOwnFoldLowerStrengthThreshold 3 1 γr₂ 2 ↔ γr₁ = γr₂)) := by
  intro h
  have heq : (1 : ℝ) = 3 / 4 :=
    (h 1 (3 / 4) (by norm_num) (by norm_num)).1
      stockOwnFoldLowerStrengthThreshold_three_one_one_two_eq_three_quarters
  norm_num at heq

/-- The lower threshold is strictly smaller at `γr = 1/2` than at `γr = 3/4`. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_half_two_lt_three_quarters :
    stockOwnFoldLowerStrengthThreshold 3 1 (1 / 2) 2 <
      stockOwnFoldLowerStrengthThreshold 3 1 (3 / 4) 2 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_gammaR_half_eta_two,
    stockOwnLossRatio_three_one_gammaR_three_quarters_eta_two]
  norm_num

/-- The lower threshold is strictly larger at `γr = 1` than at `γr = 2`. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_two_two_lt_one :
    stockOwnFoldLowerStrengthThreshold 3 1 2 2 <
      stockOwnFoldLowerStrengthThreshold 3 1 1 2 := by
  rw [stockOwnFoldLowerStrengthThreshold_lt_iff_ratio_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [stockOwnLossRatio_three_one_gammaR_one_eta_two,
    stockOwnLossRatio_three_one_gammaR_two_eta_two]
  norm_num

/-- Dropping `stockLossC ≤ stockLossS` refutes unconditional monotonicity of
the lower fold threshold in `γr`: `3/4 < 2` but the lower threshold falls. -/
theorem not_unconditional_stockOwnFoldLowerStrengthThreshold_monotone_gammaR_three_one_two :
    ¬ (∀ γr₁ γr₂ : ℝ, 0 < γr₁ → γr₁ ≤ γr₂ →
      stockOwnFoldLowerStrengthThreshold 3 1 γr₁ 2 ≤
        stockOwnFoldLowerStrengthThreshold 3 1 γr₂ 2) := by
  intro h
  have hle := h (3 / 4) 2 (by norm_num) (by norm_num)
  have hlt := stockOwnFoldLowerStrengthThreshold_three_one_two_two_lt_one
  rw [stockOwnFoldLowerStrengthThreshold_three_one_one_two_eq_three_quarters] at hlt
  linarith

/-- On the fresh slice the lower fold threshold is not monotone in `γr`. -/
theorem not_monotone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_two :
    ¬ Monotone (fun γr : ℝ =>
      stockOwnFoldLowerStrengthThreshold 3 1 γr 2) := by
  intro hmono
  have hle := hmono (show (3 / 4 : ℝ) ≤ 2 by norm_num)
  have hlt := stockOwnFoldLowerStrengthThreshold_three_one_two_two_lt_one
  rw [stockOwnFoldLowerStrengthThreshold_three_one_one_two_eq_three_quarters] at hlt
  exact (not_le_of_gt hlt) hle

/-- On the fresh slice the lower fold threshold is not antitone in `γr`. -/
theorem not_antitone_stockOwnFoldLowerStrengthThreshold_gammaR_three_one_two :
    ¬ Antitone (fun γr : ℝ =>
      stockOwnFoldLowerStrengthThreshold 3 1 γr 2) := by
  intro hanti
  have hle := hanti (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
  exact (not_le_of_gt
    stockOwnFoldLowerStrengthThreshold_three_one_half_two_lt_three_quarters) hle

/-! ## Discriminant sign and the `log 2` barrier -/

/-- At the fresh slice, the lower fold threshold is strictly above `1/10`. -/
theorem one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_one_two :
    (1 / 10 : ℝ) < stockOwnFoldLowerStrengthThreshold 3 1 1 2 := by
  have hH : 0 ≤ stockHoldLoss 3 1 1 2 := (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 1 2 := stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldLowerStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_gammaR_one_eta_two]
  have hs : Real.sqrt (2 / 11) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).2 (by norm_num)
  have hden : 0 < 1 + Real.sqrt (2 / 11) := by positivity
  have hratio : (1 / 3 : ℝ) < (1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11)) := by
    rw [lt_div_iff₀ hden]
    nlinarith [hs]
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hstep1 : (693 / 1000 : ℝ) * (1 / 3) < Real.log 2 * (1 / 3) :=
    mul_lt_mul_of_pos_right hlog (by norm_num)
  have hstep2 : Real.log 2 * (1 / 3) <
      Real.log 2 * ((1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11))) :=
    mul_lt_mul_of_pos_left hratio hlogpos
  have hprod : (693 / 1000 : ℝ) * (1 / 3) <
      Real.log 2 * (1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11)) := by
    calc
      (693 / 1000 : ℝ) * (1 / 3) < Real.log 2 * (1 / 3) := hstep1
      _ < Real.log 2 * ((1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11))) := hstep2
      _ = Real.log 2 * (1 - Real.sqrt (2 / 11)) / (1 + Real.sqrt (2 / 11)) := by ring
  linarith

/-- At the fresh slice, the upper fold threshold is strictly above `1`. -/
theorem one_lt_stockOwnFoldStrengthThreshold_three_one_one_two :
    (1 : ℝ) < stockOwnFoldStrengthThreshold 3 1 1 2 := by
  have hH : 0 ≤ stockHoldLoss 3 1 1 2 := (stockHoldLoss_pos (by norm_num) (by norm_num)).le
  have hU : 0 < stockUseLoss 3 1 1 2 := stockUseLoss_pos (by norm_num) (by norm_num)
  rw [stockOwnFoldStrengthThreshold_eq_lossRatio hH hU,
    stockOwnLossRatio_three_one_gammaR_one_eta_two]
  have hsq : Real.sqrt ((2 / 5 : ℝ) ^ 2) < Real.sqrt (2 / 11) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : (2 / 5 : ℝ) < Real.sqrt (2 / 11) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)] using hsq
  have hden : 0 < 1 - Real.sqrt (2 / 11) := by
    have : Real.sqrt (2 / 11) < 1 :=
      (Real.sqrt_lt' zero_lt_one).2 (by norm_num)
    linarith
  have hratio : (7 / 3 : ℝ) < (1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11)) := by
    rw [lt_div_iff₀ hden]
    nlinarith [hs]
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hstep1 : (693 / 1000 : ℝ) * (7 / 3) < Real.log 2 * (7 / 3) :=
    mul_lt_mul_of_pos_right hlog (by norm_num)
  have hstep2 : Real.log 2 * (7 / 3) <
      Real.log 2 * ((1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11))) :=
    mul_lt_mul_of_pos_left hratio hlogpos
  have hprod : (693 / 1000 : ℝ) * (7 / 3) <
      Real.log 2 * (1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11)) := by
    calc
      (693 / 1000 : ℝ) * (7 / 3) < Real.log 2 * (7 / 3) := hstep1
      _ < Real.log 2 * ((1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11))) := hstep2
      _ = Real.log 2 * (1 + Real.sqrt (2 / 11)) / (1 - Real.sqrt (2 / 11)) := by ring
  linarith

/-- Positivity of the fold discriminant does not force `log 2 < β`: at the
fresh slice it holds at `β = 1/10`. -/
theorem stockOwnFoldDiscriminant_pos_three_one_one_two_one_tenth :
    0 < stockOwnFoldDiscriminant 3 1 1 2 (1 / 10) := by
  apply (stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) (1 / 10)).2
  exact Or.inl one_tenth_lt_stockOwnFoldLowerStrengthThreshold_three_one_one_two

/-- Above `log 2` the fold discriminant need not be nonnegative: at the fresh
slice it is strictly negative at `β = 1`. -/
theorem stockOwnFoldDiscriminant_neg_three_one_one_two_one :
    stockOwnFoldDiscriminant 3 1 1 2 1 < 0 := by
  apply (stockOwnFoldDiscriminant_neg_iff
    (by norm_num) (by norm_num) (by norm_num) 1).2
  constructor
  · have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
      (γh := 3) (ζ := 1) (γr := 1) (η := 2) (by norm_num) (by norm_num) (by norm_num)
    have hlog : Real.log 2 < (1 : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith
  · exact one_lt_stockOwnFoldStrengthThreshold_three_one_one_two

/-- Over-strong conditional law refuted: `0 < β` and nonnegative discriminant
do not imply `log 2 < β`. -/
theorem not_discriminant_pos_imp_log_two_lt_three_one_one_two :
    ¬ (∀ β : ℝ, 0 < β → 0 < stockOwnFoldDiscriminant 3 1 1 2 β →
      Real.log 2 < β) := by
  intro h
  have hβ := h (1 / 10) (by norm_num)
    stockOwnFoldDiscriminant_pos_three_one_one_two_one_tenth
  have hlog : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- Over-strong conditional law refuted: `log 2 < β` does not imply
nonnegative discriminant. -/
theorem not_log_two_lt_imp_discriminant_nonneg_three_one_one_two :
    ¬ (∀ β : ℝ, Real.log 2 < β →
      0 ≤ stockOwnFoldDiscriminant 3 1 1 2 β) := by
  intro h
  have hnn := h 1 (by linarith [Real.log_two_lt_d9])
  have hneg := stockOwnFoldDiscriminant_neg_three_one_one_two_one
  linarith

/-- Corrected conditional law above `log 2`: positivity of the discriminant
is equivalent to being strictly above the upper fold threshold. -/
theorem stockOwnFoldDiscriminant_pos_iff_upper_lt_of_log_two_lt_three_one_one_two
    {β : ℝ} (hβ : Real.log 2 < β) :
    0 < stockOwnFoldDiscriminant 3 1 1 2 β ↔
      stockOwnFoldStrengthThreshold 3 1 1 2 < β := by
  have hlow := stockOwnFoldLowerStrengthThreshold_lt_log_two
    (γh := 3) (ζ := 1) (γr := 1) (η := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) β]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt_of_ge (le_of_lt (hlow.trans hβ)))
    · exact h
  · intro h
    exact Or.inr h

/-- Corrected conditional law below `log 2`: positivity of the discriminant
is equivalent to being strictly below the lower fold threshold. -/
theorem stockOwnFoldDiscriminant_pos_iff_lt_lower_of_lt_log_two_three_one_one_two
    {β : ℝ} (hβ : β < Real.log 2) :
    0 < stockOwnFoldDiscriminant 3 1 1 2 β ↔
      β < stockOwnFoldLowerStrengthThreshold 3 1 1 2 := by
  have hup := log_two_lt_stockOwnFoldStrengthThreshold
    (γh := 3) (ζ := 1) (γr := 1) (η := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [stockOwnFoldDiscriminant_pos_iff
    (by norm_num) (by norm_num) (by norm_num) β]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt_of_ge (le_of_lt (hβ.trans hup)))
  · intro h
    exact Or.inl h

end SafeAgents.StockChain.OwnFixedPoint.FreshConditionalCounterexamples

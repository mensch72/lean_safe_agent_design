import Trial.Power.Axioms.WaitWeightFoldBridge
import Trial.Power.OwnReference.TwoRatesBridge

/-!
# A fresh rational wait-weight / round-loss / fold-threshold bridge at `13/34`
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ThirteenThirtyFourthsWaitWeightPlanFoldBridge

open Finset SafeAgents SafeAgents.TwoRates
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.TwoRatesBridge
open SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge

/-! ## General conic identities on the slice `γh = 3`, `ζ = η = 1` -/

theorem stockHoldLoss_three_one_eq_conic (r : ℝ) :
    stockHoldLoss 3 1 r 1 = (2 * r ^ 2 + r + 1) / 4 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

theorem stockUseLoss_three_one_eq_square (r : ℝ) :
    stockUseLoss 3 1 r 1 = (2 * r + 1) ^ 2 / 4 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]
  ring

theorem two_mul_sq_add_add_one_of_param {m n : ℝ} (hD : m ^ 2 - 2 * n ^ 2 ≠ 0) :
    2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) ^ 2 +
        (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2) + 1 =
      ((m * n - m ^ 2 - 2 * n ^ 2) / (m ^ 2 - 2 * n ^ 2)) ^ 2 := by
  field_simp [hD]
  ring

theorem stockHoldLoss_three_one_of_param {m n : ℝ} (hD : m ^ 2 - 2 * n ^ 2 ≠ 0) :
    stockHoldLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      ((m * n - m ^ 2 - 2 * n ^ 2) / (2 * (m ^ 2 - 2 * n ^ 2))) ^ 2 := by
  rw [stockHoldLoss_three_one_eq_conic, two_mul_sq_add_add_one_of_param hD]
  field_simp [hD]
  ring

theorem stockUseLoss_three_one_of_param {m n : ℝ} (hD : m ^ 2 - 2 * n ^ 2 ≠ 0) :
    stockUseLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      ((m ^ 2 - 4 * m * n) / (2 * (m ^ 2 - 2 * n ^ 2))) ^ 2 := by
  rw [stockUseLoss_three_one_eq_square]
  have h1 : 2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1 =
      (m ^ 2 - 4 * m * n) / (m ^ 2 - 2 * n ^ 2) := by
    field_simp [hD]
    ring
  rw [h1]
  field_simp [hD]
  ring

theorem sqrt_sq_div (a b : ℝ) : Real.sqrt ((a / b) ^ 2) = |a| / |b| := by
  rw [Real.sqrt_sq_eq_abs, abs_div]

theorem sqrt_stockHoldLoss_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0) :
    Real.sqrt (stockHoldLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1) =
      |m * n - m ^ 2 - 2 * n ^ 2| / (2 * |m ^ 2 - 2 * n ^ 2|) := by
  rw [stockHoldLoss_three_one_of_param hD, sqrt_sq_div]
  rw [show |2 * (m ^ 2 - 2 * n ^ 2)| = 2 * |m ^ 2 - 2 * n ^ 2| by
    rw [abs_mul]
    norm_num]

theorem sqrt_stockUseLoss_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0) :
    Real.sqrt (stockUseLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1) =
      |m ^ 2 - 4 * m * n| / (2 * |m ^ 2 - 2 * n ^ 2|) := by
  rw [stockUseLoss_three_one_of_param hD, sqrt_sq_div]
  rw [show |2 * (m ^ 2 - 2 * n ^ 2)| = 2 * |m ^ 2 - 2 * n ^ 2| by
    rw [abs_mul]
    norm_num]

/-! ## General rational-parametrisation laws on the slice -/

theorem stockOwnLossRatio_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0)
    (hr : 0 < (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) :
    stockOwnLossRatio 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      ((m * n - m ^ 2 - 2 * n ^ 2) / (m ^ 2 - 4 * m * n)) ^ 2 := by
  have h2D : 2 * (m ^ 2 - 2 * n ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hD
  have hB : m ^ 2 - 4 * m * n ≠ 0 := by
    intro hB0
    have h2 : 2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1 =
        (m ^ 2 - 4 * m * n) / (m ^ 2 - 2 * n ^ 2) := by
      field_simp [hD]
      ring
    have h1 : 2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1 = 0 := by
      rw [h2, hB0]
      ring
    nlinarith
  unfold stockOwnLossRatio
  rw [stockHoldLoss_three_one_of_param hD, stockUseLoss_three_one_of_param hD]
  rw [div_pow, div_pow]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 h2D)]
  rw [div_pow]

theorem abs_lt_abs_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0)
    (hr : 0 < (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) :
    |m * n - m ^ 2 - 2 * n ^ 2| < |m ^ 2 - 4 * m * n| := by
  have hHform : stockHoldLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) ^ 2 +
        ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1) / 4 :=
    stockHoldLoss_three_one_eq_conic _
  have hUform : stockUseLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1) ^ 2 / 4 :=
    stockUseLoss_three_one_eq_square _
  have hHU : stockHoldLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 <
      stockUseLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 := by
    rw [hHform, hUform]
    have hdiff : (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1) ^ 2 / 4 -
        (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) ^ 2 +
          ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 1) / 4 =
        ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) *
          (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 3) / 4 := by
      ring
    have hpos : 0 < ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) *
        (2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 3) / 4 := by
      have h2 : 0 < 2 * ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) + 3 := by linarith
      positivity
    linarith
  have hHnonneg : 0 ≤ stockHoldLoss 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 := by
    rw [stockHoldLoss_three_one_of_param hD]
    positivity
  have hs := Real.sqrt_lt_sqrt hHnonneg hHU
  rw [sqrt_stockHoldLoss_three_one_of_param hD,
    sqrt_stockUseLoss_three_one_of_param hD] at hs
  have hDpos : 0 < |m ^ 2 - 2 * n ^ 2| := abs_pos.mpr hD
  have h2D : 0 < 2 * |m ^ 2 - 2 * n ^ 2| := by positivity
  exact (div_lt_div_iff_of_pos_right h2D).mp hs

lemma div_ratio_of_div (a b c : ℝ) (hc : c ≠ 0) (hba : b - a ≠ 0) :
    (b / c + a / c) / (b / c - a / c) = (b + a) / (b - a) := by
  field_simp [hc, hba]

lemma div_ratio_inv_of_div (a b c : ℝ) (hc : c ≠ 0)
    (hsum : b + a ≠ 0) (hdiff : b - a ≠ 0) :
    (b / c - a / c) / (b / c + a / c) = (b - a) / (b + a) := by
  field_simp [hc, hsum, hdiff]

theorem stockOwnFoldStrengthThreshold_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0)
    (hr : 0 < (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) :
    stockOwnFoldStrengthThreshold 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      ((|m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2|) /
        (|m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2|)) * Real.log 2 := by
  have habs := abs_lt_abs_of_param hD hr
  have hDpos : 0 < |m ^ 2 - 2 * n ^ 2| := abs_pos.mpr hD
  have hc : 2 * |m ^ 2 - 2 * n ^ 2| ≠ 0 := by positivity
  have hdiff : |m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2| ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt habs)
  unfold stockOwnFoldStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_of_param hD,
    sqrt_stockHoldLoss_three_one_of_param hD]
  have hratio := div_ratio_of_div (|m * n - m ^ 2 - 2 * n ^ 2|)
    (|m ^ 2 - 4 * m * n|) (2 * |m ^ 2 - 2 * n ^ 2|) hc hdiff
  rw [mul_div_assoc]
  rw [show (|m ^ 2 - 4 * m * n| / (2 * |m ^ 2 - 2 * n ^ 2|) +
      |m * n - m ^ 2 - 2 * n ^ 2| / (2 * |m ^ 2 - 2 * n ^ 2|)) /
        (|m ^ 2 - 4 * m * n| / (2 * |m ^ 2 - 2 * n ^ 2|) -
          |m * n - m ^ 2 - 2 * n ^ 2| / (2 * |m ^ 2 - 2 * n ^ 2|)) =
      (|m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2|) /
        (|m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2|) from hratio]
  ring

theorem stockOwnFoldLowerStrengthThreshold_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0)
    (hr : 0 < (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) :
    stockOwnFoldLowerStrengthThreshold 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      ((|m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2|) /
        (|m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2|)) * Real.log 2 := by
  have habs := abs_lt_abs_of_param hD hr
  have h1 : 0 ≤ |m * n - m ^ 2 - 2 * n ^ 2| := abs_nonneg _
  have h2 : 0 < |m ^ 2 - 4 * m * n| := lt_of_le_of_lt h1 habs
  have hDpos : 0 < |m ^ 2 - 2 * n ^ 2| := abs_pos.mpr hD
  have hc : 2 * |m ^ 2 - 2 * n ^ 2| ≠ 0 := by positivity
  have hsum : |m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2| ≠ 0 := by positivity
  have hdiff : |m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2| ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt habs)
  unfold stockOwnFoldLowerStrengthThreshold
  rw [sqrt_stockUseLoss_three_one_of_param hD,
    sqrt_stockHoldLoss_three_one_of_param hD]
  have hratio := div_ratio_inv_of_div (|m * n - m ^ 2 - 2 * n ^ 2|)
    (|m ^ 2 - 4 * m * n|) (2 * |m ^ 2 - 2 * n ^ 2|) hc hsum hdiff
  rw [mul_div_assoc]
  rw [show (|m ^ 2 - 4 * m * n| / (2 * |m ^ 2 - 2 * n ^ 2|) -
      |m * n - m ^ 2 - 2 * n ^ 2| / (2 * |m ^ 2 - 2 * n ^ 2|)) /
        (|m ^ 2 - 4 * m * n| / (2 * |m ^ 2 - 2 * n ^ 2|) +
          |m * n - m ^ 2 - 2 * n ^ 2| / (2 * |m ^ 2 - 2 * n ^ 2|)) =
      (|m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2|) /
        (|m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2|) from hratio]
  ring

theorem stockOwnFoldThresholdGap_three_one_of_param {m n : ℝ}
    (hD : m ^ 2 - 2 * n ^ 2 ≠ 0)
    (hr : 0 < (n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) :
    stockOwnFoldThresholdGap 3 1 ((n ^ 2 - 2 * m * n) / (m ^ 2 - 2 * n ^ 2)) 1 =
      (4 * |m ^ 2 - 4 * m * n| * |m * n - m ^ 2 - 2 * n ^ 2| /
        (|m ^ 2 - 4 * m * n| ^ 2 - |m * n - m ^ 2 - 2 * n ^ 2| ^ 2)) * Real.log 2 := by
  have habs := abs_lt_abs_of_param hD hr
  have h1 : 0 ≤ |m * n - m ^ 2 - 2 * n ^ 2| := abs_nonneg _
  have hBpos : 0 < |m ^ 2 - 4 * m * n| := lt_of_le_of_lt h1 habs
  have hsum : |m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2| ≠ 0 := by positivity
  have hdiff : |m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2| ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt habs)
  have hsq : |m ^ 2 - 4 * m * n| ^ 2 - |m * n - m ^ 2 - 2 * n ^ 2| ^ 2 ≠ 0 := by
    have hfactor : |m ^ 2 - 4 * m * n| ^ 2 - |m * n - m ^ 2 - 2 * n ^ 2| ^ 2 =
        (|m ^ 2 - 4 * m * n| - |m * n - m ^ 2 - 2 * n ^ 2|) *
          (|m ^ 2 - 4 * m * n| + |m * n - m ^ 2 - 2 * n ^ 2|) := by ring
    rw [hfactor]
    exact mul_ne_zero hdiff hsum
  unfold stockOwnFoldThresholdGap
  rw [stockOwnFoldStrengthThreshold_three_one_of_param hD hr,
    stockOwnFoldLowerStrengthThreshold_three_one_of_param hD hr]
  field_simp [hsum, hdiff, hsq]
  ring


/-! ## The concrete `13/34` tuple: `(m, n) = (10, 13)` -/

/-- At the fresh ratio `13/34` the hold loss is `121/289`. -/
theorem stockHoldLoss_three_one_thirteen_thirtyfourths :
    stockHoldLoss 3 1 (13 / 34 : ℝ) 1 = 121 / 289 := by
  have h := stockHoldLoss_three_one_of_param (m := (10 : ℝ)) (n := (13 : ℝ))
    (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

/-- At the fresh ratio `13/34` the use loss is `225/289`. -/
theorem stockUseLoss_three_one_thirteen_thirtyfourths :
    stockUseLoss 3 1 (13 / 34 : ℝ) 1 = 225 / 289 := by
  have h := stockUseLoss_three_one_of_param (m := (10 : ℝ)) (n := (13 : ℝ))
    (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

/-- At the fresh ratio `13/34` the loss ratio is `121/225`. -/
theorem stockOwnLossRatio_three_one_thirteen_thirtyfourths :
    stockOwnLossRatio 3 1 (13 / 34 : ℝ) 1 = 121 / 225 := by
  have h := stockOwnLossRatio_three_one_of_param (m := (10 : ℝ)) (n := (13 : ℝ))
    (by norm_num) (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

/-- At the fresh ratio `13/34` the upper threshold is `(13/2) log 2`. -/
theorem stockOwnFoldStrengthThreshold_three_one_thirteen_thirtyfourths :
    stockOwnFoldStrengthThreshold 3 1 (13 / 34 : ℝ) 1 =
      (13 / 2) * Real.log 2 := by
  have h := stockOwnFoldStrengthThreshold_three_one_of_param (m := (10 : ℝ))
    (n := (13 : ℝ)) (by norm_num) (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

/-- At the fresh ratio `13/34` the lower threshold is `(2/13) log 2`. -/
theorem stockOwnFoldLowerStrengthThreshold_three_one_thirteen_thirtyfourths :
    stockOwnFoldLowerStrengthThreshold 3 1 (13 / 34 : ℝ) 1 =
      (2 / 13) * Real.log 2 := by
  have h := stockOwnFoldLowerStrengthThreshold_three_one_of_param (m := (10 : ℝ))
    (n := (13 : ℝ)) (by norm_num) (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

/-- At the fresh ratio `13/34` the threshold gap is `(165/26) log 2`. -/
theorem stockOwnFoldThresholdGap_three_one_thirteen_thirtyfourths :
    stockOwnFoldThresholdGap 3 1 (13 / 34 : ℝ) 1 =
      (165 / 26) * Real.log 2 := by
  have h := stockOwnFoldThresholdGap_three_one_of_param (m := (10 : ℝ))
    (n := (13 : ℝ)) (by norm_num) (by norm_num)
  have hr : ((13 : ℝ) ^ 2 - 2 * 10 * 13) / ((10 : ℝ) ^ 2 - 2 * 13 ^ 2) =
      13 / 34 := by norm_num
  rw [hr] at h
  rw [h]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.ThirteenThirtyFourthsWaitWeightPlanFoldBridge

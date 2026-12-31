import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryRates

/-!
# Explicit large-`γh` convergence rates for the own-reference fold thresholds

For `γh ≥ 1`, the first stock power is bounded by `γh ^ (-η)`.  Since the
second stock power is independent of `γh` and lies strictly between zero and
one, the limiting pure-loss ratio is nondegenerate.  The general ratio and
Möbius estimates therefore give explicit `O(γh ^ (-η))` errors for both fold
thresholds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.GammahInfinity
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

variable {γh ζ γr η : ℝ}

/-! ## The first stock power at large `γh` -/

/-- For `γh ≥ 1`, the first stock power is at most `γh ^ (-η)`. -/
lemma stockLossS_le_gammah_rpow_neg_eta_of_one_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) :
    stockLossS γh ζ η ≤ γh ^ (-η) := by
  have hγh0 : 0 < γh := zero_lt_one.trans_le hγh
  have hθ : 0 ≤ η / ζ := (div_pos hη hζ).le
  have hgpos : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh0 ζ
  have hAle : γh ^ ζ ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith
  have h := Real.rpow_le_rpow_of_nonpos hgpos hAle (neg_nonpos.mpr hθ)
  have hpow : (γh ^ ζ) ^ (-(η / ζ)) = γh ^ (-η) := by
    rw [← Real.rpow_mul hγh0.le]
    congr 1
    field_simp [hζ.ne']
  simpa only [stockLossS, hpow] using h

/-- Absolute error of the first stock power from its large-`γh` limit zero. -/
lemma abs_stockLossS_gammah_atTop_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) :
    |stockLossS γh ζ η| ≤ γh ^ (-η) := by
  rw [abs_of_pos (stockLossS_pos (zero_le_one.trans hγh))]
  exact stockLossS_le_gammah_rpow_neg_eta_of_one_le hγh hζ hη

/-! ## Ratio error and a nondegenerate ratio box -/

/-- Explicit `O(γh ^ (-η) / γr)` ratio error at large `γh`. -/
lemma abs_foldLossRatio_stock_gammah_atTop_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 0 (stockLossC ζ η) γr| ≤ γh ^ (-η) / γr := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η :=
    (stockLossS_pos (zero_le_one.trans hγh)).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hratio := abs_foldLossRatio_sub_le_of_left
    (S := stockLossS γh ζ η) (S₀ := 0) (c := stockLossC ζ η) (r := γr)
    hS0 le_rfl hc0 hc1 hγr
  have hS : |stockLossS γh ζ η - 0| ≤ γh ^ (-η) := by
    simpa only [sub_zero] using abs_stockLossS_gammah_atTop_le hγh hζ hη
  exact hratio.trans (div_le_div_of_nonneg_right hS hγr.le)

/-- The large-`γh` limiting ratio is strictly positive. -/
lemma foldLossRatio_zero_stockLossC_pos (hγr : 0 < γr) :
    0 < foldLossRatio 0 (stockLossC ζ η) γr :=
  foldLossRatio_pos_of_right_pos le_rfl (stockLossC_pos ζ η) hγr

/-- The large-`γh` limiting ratio is strictly below one. -/
lemma foldLossRatio_zero_stockLossC_lt_one
    (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    foldLossRatio 0 (stockLossC ζ η) γr < 1 :=
  foldLossRatio_lt_one le_rfl zero_le_one (stockLossC_lt_one hθ) hγr

/-- The ratio at `S = 1` supplies a fixed upper box endpoint below one. -/
lemma foldLossRatio_one_stockLossC_lt_one
    (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    foldLossRatio 1 (stockLossC ζ η) γr < 1 :=
  foldLossRatio_lt_one zero_le_one le_rfl (stockLossC_lt_one hθ) hγr

/-- The varying ratio lies above the large-`γh` limiting ratio. -/
lemma foldLossRatio_zero_stockLossC_le_stock
    (hγh : 0 ≤ γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    foldLossRatio 0 (stockLossC ζ η) γr ≤
      foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
  foldLossRatio_mono_left le_rfl (stockLossS_pos hγh).le
    (stockLossC_lt_one hθ) hγr

/-- The varying ratio lies below the fixed ratio at `S = 1`. -/
lemma foldLossRatio_stock_le_one_stockLossC
    (hγh : 0 ≤ γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr :=
  foldLossRatio_mono_left (stockLossS_pos hγh).le
    (stockLossS_le_one_of_nonneg hγh hθ.le) (stockLossC_lt_one hθ) hγr

/-! ## The explicit radical limit -/

/-- The large-`γh` limiting ratio is the ratio of the explicit limiting losses. -/
lemma foldLossRatio_zero_stockLossC_eq_div (ζ γr η : ℝ) :
    foldLossRatio 0 (stockLossC ζ η) γr =
      stockGammahInfHoldLoss ζ γr η / stockGammahInfUseLoss ζ γr η := by
  unfold foldLossRatio stockGammahInfHoldLoss stockGammahInfUseLoss stockLossC
  ring

/-- The lower Möbius limit agrees with the existing large-`γh` radical limit. -/
lemma foldLowerMobius_gammah_atTop_eq_radical (hγr : 0 < γr) :
    foldLowerMobius (Real.log 2) (foldLossRatio 0 (stockLossC ζ η) γr) =
      Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η)) := by
  rw [foldLossRatio_zero_stockLossC_eq_div]
  simpa only [stockGammahInfHoldLoss, stockGammahInfUseLoss, stockLossC] using
    (foldLowerMobius_div_eq (L := Real.log 2)
      (H := stockGammahInfHoldLoss ζ γr η) (U := stockGammahInfUseLoss ζ γr η)
      (stockGammahInfUseLoss_pos ζ η hγr) (stockGammahInfHoldLoss_pos ζ η hγr).le)

/-- The upper Möbius limit agrees with the existing large-`γh` radical limit. -/
lemma foldUpperMobius_gammah_atTop_eq_radical (hγr : 0 < γr) :
    foldUpperMobius (Real.log 2) (foldLossRatio 0 (stockLossC ζ η) γr) =
      Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η)) := by
  rw [foldLossRatio_zero_stockLossC_eq_div]
  simpa only [stockGammahInfHoldLoss, stockGammahInfUseLoss, stockLossC] using
    (foldUpperMobius_div_eq (L := Real.log 2)
      (H := stockGammahInfHoldLoss ζ γr η) (U := stockGammahInfUseLoss ζ γr η)
      (stockGammahInfUseLoss_pos ζ η hγr) (stockGammahInfHoldLoss_pos ζ η hγr).le)

/-! ## Explicit threshold rates at large `γh` -/

/-- Explicit convergence rate for the lower fold threshold as `γh → ∞`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammah_atTop_sub_limit_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η))| ≤
      (2 * Real.log 2 / Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) *
        (γh ^ (-η) / γr) := by
  have hγh0 : 0 ≤ γh := zero_le_one.trans hγh
  rw [← foldLowerMobius_gammah_atTop_eq_radical (ζ := ζ) (γr := γr) (η := η) hγr,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh0 hγr.le).le (stockUseLoss_pos hγh0 hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh0).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hqinf : 0 < foldLossRatio 0 (stockLossC ζ η) γr :=
    foldLossRatio_zero_stockLossC_pos hγr
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 0 (stockLossC ζ η) γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Explicit convergence rate for the upper fold threshold as `γh → ∞`.
The fixed ratio box with endpoints at `S = 0` and `S = 1` keeps the
Möbius constant uniform for all `γh ≥ 1`. -/
theorem abs_stockOwnFoldStrengthThreshold_gammah_atTop_sub_limit_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (γr * (1 + γr)) + Real.sqrt (γr ^ 2 * stockLossC ζ η)) /
        (Real.sqrt (γr * (1 + γr)) - Real.sqrt (γr ^ 2 * stockLossC ζ η))| ≤
      (2 * Real.log 2 /
        ((1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2 *
          Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr))) *
        (γh ^ (-η) / γr) := by
  have hγh0 : 0 ≤ γh := zero_le_one.trans hγh
  rw [← foldUpperMobius_gammah_atTop_eq_radical (ζ := ζ) (γr := γr) (η := η) hγr,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh0 hγr.le).le (stockUseLoss_pos hγh0 hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh0).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hqinf : 0 < foldLossRatio 0 (stockLossC ζ η) γr :=
    foldLossRatio_zero_stockLossC_pos hγr
  have hqle0 : foldLossRatio 0 (stockLossC ζ η) γr ≤
      foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_zero_stockLossC_le_stock hγh0 hθ hγr
  have hqle1 : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_stock_le_one_stockLossC hγh0 hθ hγr
  have hq01 : foldLossRatio 0 (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr := hqle0.trans hqle1
  have hq10 : 0 ≤ foldLossRatio 1 (stockLossC ζ η) γr := hqinf.le.trans hq01
  have hq11 : foldLossRatio 1 (stockLossC ζ η) γr < 1 :=
    foldLossRatio_one_stockLossC_lt_one hθ hγr
  have hr : Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hq10 hq11
    simpa using h
  have hmob := abs_foldUpperMobius_sub_le_of_right_pos
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio 0 (stockLossC ζ η) γr)
    (r := Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr))
    hq0 hqinf (Real.sqrt_le_sqrt hqle1) (Real.sqrt_le_sqrt hq01) hr
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_gammah_atTop_le hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

import Trial.Power.OwnReference.StockOwnFoldThresholdGammahInfinityRates
import Trial.Power.OwnReference.StockOwnFoldThresholdGammahZeroSecondOrder
import Trial.Power.OwnReference.StockOwnFoldThresholdGammaRSecondOrder

/-!
# Second-order fold-threshold expansions at large `γh`

The first stock power tends to zero and is at most `γh ^ (-η)` for `γh ≥ 1`.
Composing the exact quadratic expansion of the pure-loss ratio with the
Möbius remainder estimates gives threshold expansions whose remaining error
is explicitly `O(γh ^ (-2 * η))`.  The upper expansion uses the fixed ratio
box with endpoints at first stock power zero and one.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.GammahInfinity

variable {L q q₀ q₁ d E F : ℝ}

/-- A linear-expansion error budget propagates through the upper Möbius map
on a two-sided ratio box `0 ≤ q ≤ q₁ < 1`. -/
lemma abs_foldUpperMobius_sub_linear_sub_le_of_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₁ : q ≤ q₁)
    (hq₀1 : q₀ < 1) (hq₁1 : q₁ < 1)
    {d E F : ℝ} (hδ : |q - q₀| ≤ E) (hrem : |q - q₀ - d| ≤ F) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * d / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
      (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * F := by
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have ht1 : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  have hq₁0 : 0 ≤ q₁ := hq.trans hqq₁
  have ht₁ : Real.sqrt q₁ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₁0 hq₁1
    simpa using h
  have hden : 0 < Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2 := by positivity
  have hmob := abs_foldUpperMobius_secondOrder_remainder_le_of_le_of_error
    (L := L) (q := q) (q₀ := q₀) (q₁ := q₁)
    hq hq₀ hqq₁ hq₀1 hq₁1 hδ
  have hid : foldUpperMobius L q - foldUpperMobius L q₀ -
      L * d / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) =
      (foldUpperMobius L q - foldUpperMobius L q₀ -
        L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) +
      L * (q - q₀ - d) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) := by
    ring
  rw [hid]
  calc
    |(foldUpperMobius L q - foldUpperMobius L q₀ -
        L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) +
      L * (q - q₀ - d) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
      |foldUpperMobius L q - foldUpperMobius L q₀ -
        L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| +
      |L * (q - q₀ - d) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| :=
      abs_add_le _ _
    _ ≤ (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * E ^ 2 +
      |L * (q - q₀ - d) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| :=
      add_le_add hmob le_rfl
    _ = (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * |q - q₀ - d| := by
      rw [abs_div, abs_mul, abs_of_pos hden]
      ring
    _ ≤ (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * F :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem (by positivity))

variable {γh ζ γr η : ℝ}

/-- Second-order expansion of the lower own-reference fold threshold as
`γh → ∞`.  The linear term retains the exact first stock power, and the
remaining error is bounded by a constant times `(γh ^ (-η)) ^ 2`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammah_atTop_secondOrder_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      foldLowerMobius (Real.log 2) (foldLossRatio 0 (stockLossC ζ η) γr) +
      Real.log 2 *
        (stockLossS γh ζ η *
          ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
          (γr + γr ^ 2) ^ 2) /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
          (1 + Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)| ≤
      (Real.log 2 * (1 + 2 * Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) ^ 3 *
          (1 + Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)) *
        ((γh ^ (-η)) / γr) ^ 2 +
      (Real.log 2 /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
          (1 + Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)) *
        ((γh ^ (-η)) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2) := by
  have hγh0 : 0 ≤ γh := zero_le_one.trans hγh
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh0).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hcpos : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hq₀0 : 0 < foldLossRatio 0 (stockLossC ζ η) γr :=
    foldLossRatio_zero_stockLossC_pos hγr
  have hδ : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 0 (stockLossC ζ η) γr| ≤ stockLossS γh ζ η / γr := by
    have h := abs_foldLossRatio_sub_le_of_left
      (S := stockLossS γh ζ η) (S₀ := 0) (c := stockLossC ζ η) (r := γr)
      hS0 le_rfl hc0 hc1 hγr
    simpa only [sub_zero, abs_of_pos (stockLossS_pos hγh0)] using h
  have hrem : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 0 (stockLossC ζ η) γr -
      stockLossS γh ζ η *
        ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
        (γr + γr ^ 2) ^ 2| ≤
      (stockLossS γh ζ η) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2 := by
    simpa only [sub_zero, zero_add] using
      (abs_foldLossRatio_secondOrder_remainder_le_of_left
        (S := stockLossS γh ζ η) (S₀ := 0) (c := stockLossC ζ η) (r := γr)
        hS0 le_rfl hc0 hc1 hγr)
  have hmain := abs_foldLowerMobius_sub_linear_sub_le
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio 0 (stockLossC ζ η) γr)
    (d := stockLossS γh ζ η *
      ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
      (γr + γr ^ 2) ^ 2)
    (E := stockLossS γh ζ η / γr)
    (F := (stockLossS γh ζ η) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2)
    hq0 hq₀0 hδ hrem
  rw [abs_of_nonneg hlog] at hmain
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh0 hγr.le).le
      (stockUseLoss_pos hγh0 hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  refine hmain.trans ?_
  have hS : stockLossS γh ζ η ≤ γh ^ (-η) :=
    stockLossS_le_gammah_rpow_neg_eta_of_one_le hγh hζ hη
  have hsq : (stockLossS γh ζ η) ^ 2 ≤ (γh ^ (-η)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS 2
  have hsqrt : 0 < Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) :=
    Real.sqrt_pos.mpr hq₀0
  have hcoef1 : 0 ≤ Real.log 2 *
      (1 + 2 * Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) /
      (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) ^ 3 *
        (1 + Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2) := by
    positivity
  have hcoef2 : 0 ≤ Real.log 2 /
      (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
        (1 + Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2) := by
    positivity
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hcoef1
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact div_le_div_of_nonneg_right hS hγr.le
  · apply mul_le_mul_of_nonneg_left _ hcoef2
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hsq (by linarith)

/-- Second-order expansion of the upper own-reference fold threshold as
`γh → ∞`, with the same explicit quadratic error scale as the lower threshold. -/
theorem abs_stockOwnFoldStrengthThreshold_gammah_atTop_secondOrder_le
    (hγh : 1 ≤ γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      foldUpperMobius (Real.log 2) (foldLossRatio 0 (stockLossC ζ η) γr) -
      Real.log 2 *
        (stockLossS γh ζ η *
          ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
          (γr + γr ^ 2) ^ 2) /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
          (1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)| ≤
      (Real.log 2 *
        (2 / (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) +
          1 / Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) ^ 2 *
          (1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)) *
        ((γh ^ (-η)) / γr) ^ 2 +
      (Real.log 2 /
        (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
          (1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2)) *
        ((γh ^ (-η)) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2) := by
  have hγh0 : 0 ≤ γh := zero_le_one.trans hγh
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh0).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hcpos : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hq₀0 : 0 < foldLossRatio 0 (stockLossC ζ η) γr :=
    foldLossRatio_zero_stockLossC_pos hγr
  have hq₀1 : foldLossRatio 0 (stockLossC ζ η) γr < 1 :=
    foldLossRatio_zero_stockLossC_lt_one hθ hγr
  have hq₁pos : 0 < foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_pos_of_right_pos zero_le_one hcpos hγr
  have hq₁0 : 0 ≤ foldLossRatio 1 (stockLossC ζ η) γr := hq₁pos.le
  have hq₁1 : foldLossRatio 1 (stockLossC ζ η) γr < 1 :=
    foldLossRatio_one_stockLossC_lt_one hθ hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_stock_le_one_stockLossC hγh0 hθ hγr
  have hδ : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 0 (stockLossC ζ η) γr| ≤ stockLossS γh ζ η / γr := by
    have h := abs_foldLossRatio_sub_le_of_left
      (S := stockLossS γh ζ η) (S₀ := 0) (c := stockLossC ζ η) (r := γr)
      hS0 le_rfl hc0 hc1 hγr
    simpa only [sub_zero, abs_of_pos (stockLossS_pos hγh0)] using h
  have hrem : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 0 (stockLossC ζ η) γr -
      stockLossS γh ζ η *
        ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
        (γr + γr ^ 2) ^ 2| ≤
      (stockLossS γh ζ η) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2 := by
    simpa only [sub_zero, zero_add] using
      (abs_foldLossRatio_secondOrder_remainder_le_of_left
        (S := stockLossS γh ζ η) (S₀ := 0) (c := stockLossC ζ η) (r := γr)
        hS0 le_rfl hc0 hc1 hγr)
  have hmain := abs_foldUpperMobius_sub_linear_sub_le_of_le
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio 0 (stockLossC ζ η) γr)
    (q₁ := foldLossRatio 1 (stockLossC ζ η) γr)
    (d := stockLossS γh ζ η *
      ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
      (γr + γr ^ 2) ^ 2)
    (E := stockLossS γh ζ η / γr)
    (F := (stockLossS γh ζ η) ^ 2 * (1 + γr) / (γr + γr ^ 2) ^ 2)
    hq0 hq₀0 hqle hq₀1 hq₁1 hδ hrem
  rw [abs_of_nonneg hlog] at hmain
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh0 hγr.le).le
      (stockUseLoss_pos hγh0 hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  refine hmain.trans ?_
  have hS : stockLossS γh ζ η ≤ γh ^ (-η) :=
    stockLossS_le_gammah_rpow_neg_eta_of_one_le hγh hζ hη
  have hsq : (stockLossS γh ζ η) ^ 2 ≤ (γh ^ (-η)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS 2
  have hsqrt₀ : 0 < Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) :=
    Real.sqrt_pos.mpr hq₀0
  have hsqrt₀1 : Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀0.le hq₀1
    simpa using h
  have hsqrt₁1 : Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hq₁0 hq₁1
    simpa using h
  have hsub₀ : 0 < 1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) :=
    sub_pos.mpr hsqrt₀1
  have hsub₁ : 0 < 1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) :=
    sub_pos.mpr hsqrt₁1
  have hcoef1 : 0 ≤ Real.log 2 *
      (2 / (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) +
        1 / Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) /
      (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) ^ 2 *
        (1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2) := by
    apply div_nonneg
    · apply mul_nonneg hlog
      have htwo : 0 ≤ 2 / (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) :=
        div_nonneg (by norm_num) hsub₁.le
      have hinv : 0 ≤ 1 / Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) :=
        div_nonneg zero_le_one hsqrt₀.le
      linarith
    · exact mul_nonneg (pow_nonneg hsqrt₀.le 2) (pow_nonneg hsub₀.le 2)
  have hcoef2 : 0 ≤ Real.log 2 /
      (Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr) *
        (1 - Real.sqrt (foldLossRatio 0 (stockLossC ζ η) γr)) ^ 2) :=
    div_nonneg hlog (mul_nonneg hsqrt₀.le (sq_nonneg _))
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hcoef1
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact div_le_div_of_nonneg_right hS hγr.le
  · apply mul_le_mul_of_nonneg_left _ hcoef2
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hsq (by linarith)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

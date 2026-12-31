import Trial.Power.OwnReference.StockOwnFoldThresholdZetaZeroRates

/-!
# Second-order fold-threshold expansions at the small-`ζ` boundary

At `ζ → 0⁺` the pure-loss ratio tends to zero.  The natural small parameter
for the Möbius threshold maps is therefore `s = √q`, rather than a positive
base ratio.  This file subtracts the explicit linear term in `s` and bounds
the remaining error by a constant times `q = s²`.  Composition with the
existing exponential ratio bound upgrades the merged `O(√q)` threshold rates
to second-order remainder estimates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaZeroBoundary

variable {L q : ℝ}

/-- Exact second-order expansion of the lower Möbius map about ratio zero. -/
lemma foldLowerMobius_zero_secondOrder (hq : 0 ≤ q) :
    foldLowerMobius L q - L + 2 * L * Real.sqrt q =
      2 * L * q / (1 + Real.sqrt q) := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hden : 1 + Real.sqrt q ≠ 0 := by positivity
  unfold foldLowerMobius
  field_simp [hden]
  ring_nf
  rw [hsq]

/-- Exact second-order expansion of the upper Möbius map about ratio zero. -/
lemma foldUpperMobius_zero_secondOrder (hq : 0 ≤ q) (hq1 : q < 1) :
    foldUpperMobius L q - L - 2 * L * Real.sqrt q =
      2 * L * q / (1 - Real.sqrt q) := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hden : 1 - Real.sqrt q ≠ 0 := by linarith
  unfold foldUpperMobius
  field_simp [hden]
  ring_nf
  rw [hsq]

/-- The lower Möbius remainder after its linear square-root term is at most
`2 * L * q` for nonnegative `L`. -/
lemma abs_foldLowerMobius_zero_secondOrder_le (hL : 0 ≤ L) (hq : 0 ≤ q) :
    |foldLowerMobius L q - L + 2 * L * Real.sqrt q| ≤ 2 * L * q := by
  rw [foldLowerMobius_zero_secondOrder hq]
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hden : 0 < 1 + Real.sqrt q := by positivity
  rw [abs_div, abs_of_pos hden, abs_of_nonneg (by positivity : 0 ≤ 2 * L * q)]
  exact div_le_self (by positivity) (by linarith)

/-- On `0 ≤ q ≤ 1/4`, the upper Möbius remainder after its linear
square-root term is at most `4 * L * q` for nonnegative `L`. -/
lemma abs_foldUpperMobius_zero_secondOrder_le
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4) :
    |foldUpperMobius L q - L - 2 * L * Real.sqrt q| ≤ 4 * L * q := by
  have hq1 : q < 1 := by linarith
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hs_half : Real.sqrt q ≤ 1 / 2 := by nlinarith
  have hden : 0 < 1 - Real.sqrt q := by linarith
  rw [foldUpperMobius_zero_secondOrder hq hq1, abs_div, abs_of_pos hden,
    abs_of_nonneg (by positivity : 0 ≤ 2 * L * q)]
  rw [div_le_iff₀ hden]
  have hnonneg : 0 ≤ (2 * L * q) * (1 - 2 * Real.sqrt q) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

variable {γh ζ γr η : ℝ}

/-- Second-order remainder for the lower stock fold threshold, with the
first-order term written explicitly in the square root of the pure-loss ratio. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_secondOrder_le
    (hγh : 0 < γh) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2 +
      2 * Real.log 2 * Real.sqrt
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
      2 * Real.log 2 *
        foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  exact abs_foldLowerMobius_zero_secondOrder_le
    (Real.log_pos (by norm_num)).le
    (foldLossRatio_nonneg (stockLossS_pos hγh.le).le
      (stockLossC_pos ζ η).le hγr.le)

/-- Second-order remainder for the upper stock fold threshold on the small-ratio
box, with its explicit linear square-root term subtracted. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_zero_secondOrder_le
    (hγh : 0 < γh) (hγr : 0 < γr)
    (hsmall : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤ 1 / 4) :
    |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2 -
      2 * Real.log 2 * Real.sqrt
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
      4 * Real.log 2 *
        foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr := by
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  exact abs_foldUpperMobius_zero_secondOrder_le
    (Real.log_pos (by norm_num)).le
    (foldLossRatio_nonneg (stockLossS_pos hγh.le).le
      (stockLossC_pos ζ η).le hγr.le) hsmall

/-- Explicit exponential second-order remainder for the lower fold threshold
as `ζ → 0⁺`.  The remaining error is bounded by a constant times
`(3 / 2) ^ (-(η / ζ))`, the square of the small parameter in the merged rate. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_right_secondOrder_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2 +
      2 * Real.log 2 * Real.sqrt
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
      2 * Real.log 2 *
        (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) := by
  calc
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2 +
        2 * Real.log 2 * Real.sqrt
          (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
        2 * Real.log 2 *
          foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
      abs_stockOwnFoldLowerStrengthThreshold_zeta_zero_secondOrder_le hγh hγr
    _ ≤ 2 * Real.log 2 *
        (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) :=
      mul_le_mul_of_nonneg_left
        (foldLossRatio_stock_zeta_zero_right_le hγh hζ hη hγr hbase)
        (by positivity)

/-- Explicit exponential second-order remainder for the upper fold threshold
as `ζ → 0⁺`, on the same small-ratio box as the merged first-order rate. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_zero_right_secondOrder_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr)
    (hbase : (3 / 2 : ℝ) ≤ stockStartCount γh ζ)
    (hsmall : foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ)) ≤ 1 / 4) :
    |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2 -
      2 * Real.log 2 * Real.sqrt
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
      4 * Real.log 2 *
        (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) := by
  have hratio := foldLossRatio_stock_zeta_zero_right_le hγh hζ hη hγr hbase
  have hqsmall : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤ 1 / 4 :=
    hratio.trans hsmall
  calc
    |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2 -
        2 * Real.log 2 * Real.sqrt
          (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)| ≤
        4 * Real.log 2 *
          foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
      abs_stockOwnFoldStrengthThreshold_zeta_zero_secondOrder_le hγh hγr hqsmall
    _ ≤ 4 * Real.log 2 *
        (foldZetaZeroRatioBound γr * (3 / 2 : ℝ) ^ (-(η / ζ))) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

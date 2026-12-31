import Trial.Power.OwnReference.StockOwnFoldThresholdSecondOrder
import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryRates

/-!
# Second-order fold-threshold expansions at the small `γh` boundary

The exact quadratic expansion of the pure-loss ratio in the first stock power
is composed with the merged quadratic Möbius remainder estimates.  At
`γh → 0⁺`, the first-order term is written using the stock-power defect
`stockLossS - 1`; the remaining threshold error is explicitly bounded by a
constant times `(γh ^ ζ) ^ 2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries

variable {L S S₀ c r q q₀ d E F : ℝ}

/-- Exact second-order expansion of the pure-loss ratio in its first power. -/
lemma foldLossRatio_sub_eq_linear_sub_quadratic
    (S S₀ c r : ℝ) (hS : S + r + r ^ 2 ≠ 0)
    (hS₀ : S₀ + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r - foldLossRatio S₀ c r -
      (S - S₀) * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        (S₀ + r + r ^ 2) ^ 2 =
      -(S - S₀) ^ 2 * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        ((S + r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2) := by
  rw [foldLossRatio_sub_sub_left hS hS₀]
  field_simp [hS, hS₀]
  ring

/-- The quadratic remainder of the ratio expansion is bounded uniformly for
nonnegative stock powers. -/
lemma abs_foldLossRatio_secondOrder_remainder_le_of_left
    (hS : 0 ≤ S) (hS₀ : 0 ≤ S₀) (hc : 0 ≤ c) (hc1 : c < 1) (hr : 0 < r) :
    |foldLossRatio S c r - foldLossRatio S₀ c r -
      (S - S₀) * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        (S₀ + r + r ^ 2) ^ 2| ≤
      (S - S₀) ^ 2 * (1 + r) / (S₀ + r + r ^ 2) ^ 2 := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hD₀ : 0 < S₀ + r + r ^ 2 := foldLossRatio_denom_pos hS₀ hr
  have hA : 0 < r + r ^ 2 := by positivity
  have hB : 0 < (r + r ^ 2) * (1 + r) - c * r ^ 2 :=
    foldLossRatio_bracket_pos hc1 hr
  have hBr : (r + r ^ 2) * (1 + r) - c * r ^ 2 ≤
      (r + r ^ 2) * (1 + r) := foldLossRatio_bracket_le hc
  have hDA : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  have hprod : (r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2 ≤
      (S + r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hDA (sq_nonneg _)
  rw [foldLossRatio_sub_eq_linear_sub_quadratic S S₀ c r hD.ne' hD₀.ne',
    abs_div, abs_mul, abs_neg, abs_of_pos hB,
    abs_of_pos (mul_pos hD (sq_pos_of_pos hD₀)),
    abs_of_nonneg (sq_nonneg (S - S₀))]
  calc
    (S - S₀) ^ 2 * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        ((S + r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2) ≤
      (S - S₀) ^ 2 * ((r + r ^ 2) * (1 + r) - c * r ^ 2) /
        ((r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ ≤ (S - S₀) ^ 2 * ((r + r ^ 2) * (1 + r)) /
        ((r + r ^ 2) * (S₀ + r + r ^ 2) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hBr (sq_nonneg _)
    _ = (S - S₀) ^ 2 * (1 + r) / (S₀ + r + r ^ 2) ^ 2 := by
      field_simp [hA.ne', hD₀.ne']

/-- A ratio error budget and a linear-expansion remainder propagate through
the lower Möbius map without losing the explicit second-order constant. -/
lemma abs_foldLowerMobius_sub_linear_sub_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) {d E F : ℝ}
    (hδ : |q - q₀| ≤ E) (hrem : |q - q₀ - d| ≤ F) :
    |foldLowerMobius L q - foldLowerMobius L q₀ +
      L * d / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
      (|L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)) * F := by
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have hden : 0 < Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2 := by positivity
  have hmob := abs_foldLowerMobius_secondOrder_remainder_le_of_error
    (L := L) (q := q) (q₀ := q₀) (E := E) hq hq₀ hδ
  have hid : foldLowerMobius L q - foldLowerMobius L q₀ +
      L * d / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) =
      (foldLowerMobius L q - foldLowerMobius L q₀ +
        L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)) -
      L * (q - q₀ - d) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2) := by
    ring
  rw [hid]
  calc
    |(foldLowerMobius L q - foldLowerMobius L q₀ +
        L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)) -
      L * (q - q₀ - d) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| ≤
      |foldLowerMobius L q - foldLowerMobius L q₀ +
        L * (q - q₀) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| +
      |L * (q - q₀ - d) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| :=
      abs_sub _ _
    _ ≤ (|L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * E ^ 2 +
      |L * (q - q₀ - d) / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)| :=
      add_le_add hmob le_rfl
    _ = (|L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)) * |q - q₀ - d| := by
      rw [abs_div, abs_mul, abs_of_pos hden]
      ring
    _ ≤ (|L| * (1 + 2 * Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 + Real.sqrt q₀) ^ 2)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 + Real.sqrt q₀) ^ 2)) * F :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem (by positivity))

/-- The one-sided analogue for the upper Möbius map, on `0 ≤ q ≤ q₀ < 1`. -/
lemma abs_foldUpperMobius_sub_linear_sub_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₀ : q ≤ q₀) (hq₀1 : q₀ < 1)
    {d E F : ℝ} (hδ : |q - q₀| ≤ E) (hrem : |q - q₀ - d| ≤ F) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * d / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
      (|L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * F := by
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have ht1 : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  have hden : 0 < Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2 := by positivity
  have hmob := abs_foldUpperMobius_secondOrder_remainder_le_of_error
    (L := L) (q := q) (q₀ := q₀) (E := E) hq hq₀ hqq₀ hq₀1 hδ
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
    _ ≤ (|L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * E ^ 2 +
      |L * (q - q₀ - d) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| :=
      add_le_add hmob le_rfl
    _ = (|L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * |q - q₀ - d| := by
      rw [abs_div, abs_mul, abs_of_pos hden]
      ring
    _ ≤ (|L| * (1 + Real.sqrt q₀) /
        (Real.sqrt q₀ ^ 3 * (1 - Real.sqrt q₀) ^ 3)) * E ^ 2 +
      (|L| / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)) * F :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem (by positivity))

/-- Second-order expansion of the lower own-reference fold threshold as
positive `γh` tends to zero.  The linear term uses the exact stock-power
defect, and the remaining error is explicitly `O((γh ^ ζ) ^ 2)`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammah_zero_right_secondOrder_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      foldLowerMobius (Real.log 2) (foldLossRatio 1 (stockLossC ζ η) γr) +
      Real.log 2 *
        ((stockLossS γh ζ η - 1) *
          ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
          (1 + γr + γr ^ 2) ^ 2) /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2)| ≤
      (Real.log 2 * (1 + 2 * Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) ^ 3 *
          (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2)) *
        (((η / ζ) * γh ^ ζ) / γr) ^ 2 +
      (Real.log 2 /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2)) *
        (((η / ζ) * γh ^ ζ) ^ 2 * (1 + γr) / (1 + γr + γr ^ 2) ^ 2) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hcpos : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hq₀0 : 0 < foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_pos_of_right_pos zero_le_one hcpos hγr
  have hδ : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 1 (stockLossC ζ η) γr| ≤
      |stockLossS γh ζ η - 1| / γr :=
    abs_foldLossRatio_sub_le_of_left hS0 zero_le_one hc0 hc1 hγr
  have hrem : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 1 (stockLossC ζ η) γr -
      (stockLossS γh ζ η - 1) *
        ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
        (1 + γr + γr ^ 2) ^ 2| ≤
      (stockLossS γh ζ η - 1) ^ 2 * (1 + γr) / (1 + γr + γr ^ 2) ^ 2 :=
    abs_foldLossRatio_secondOrder_remainder_le_of_left
      hS0 zero_le_one hc0 hc1 hγr
  have hmain := abs_foldLowerMobius_sub_linear_sub_le
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio 1 (stockLossC ζ η) γr)
    (d := (stockLossS γh ζ η - 1) *
      ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
      (1 + γr + γr ^ 2) ^ 2)
    (E := |stockLossS γh ζ η - 1| / γr)
    (F := (stockLossS γh ζ η - 1) ^ 2 * (1 + γr) /
      (1 + γr + γr ^ 2) ^ 2)
    hq0 hq₀0 hδ hrem
  rw [abs_of_nonneg hlog] at hmain
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  refine hmain.trans ?_
  have hS : |stockLossS γh ζ η - 1| ≤ (η / ζ) * γh ^ ζ :=
    abs_stockLossS_sub_one_le_gammah_pow hγh.le hζ hη.le
  have hsq : (stockLossS γh ζ η - 1) ^ 2 ≤ ((η / ζ) * γh ^ ζ) ^ 2 := by
    rw [← sq_abs (stockLossS γh ζ η - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact div_le_div_of_nonneg_right hS hγr.le
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hsq (by linarith)

/-- Second-order expansion of the upper own-reference fold threshold as
positive `γh` tends to zero, on the same explicit small-parameter scale. -/
theorem abs_stockOwnFoldStrengthThreshold_gammah_zero_right_secondOrder_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      foldUpperMobius (Real.log 2) (foldLossRatio 1 (stockLossC ζ η) γr) -
      Real.log 2 *
        ((stockLossS γh ζ η - 1) *
          ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
          (1 + γr + γr ^ 2) ^ 2) /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2)| ≤
      (Real.log 2 * (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) ^ 3 *
          (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 3)) *
        (((η / ζ) * γh ^ ζ) / γr) ^ 2 +
      (Real.log 2 /
        (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
          (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2)) *
        (((η / ζ) * γh ^ ζ) ^ 2 * (1 + γr) / (1 + γr + γr ^ 2) ^ 2) := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hc0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hcpos : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hc0 hγr.le
  have hq₀0 : 0 < foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_pos_of_right_pos zero_le_one hcpos hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio 1 (stockLossC ζ η) γr :=
    foldLossRatio_stock_gammah_zero_right_le_limit hγh hζ hη hγr
  have hq₀1 : foldLossRatio 1 (stockLossC ζ η) γr < 1 :=
    foldLossRatio_lt_one zero_le_one le_rfl hc1 hγr
  have hδ : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 1 (stockLossC ζ η) γr| ≤
      |stockLossS γh ζ η - 1| / γr :=
    abs_foldLossRatio_sub_le_of_left hS0 zero_le_one hc0 hc1 hγr
  have hrem : |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio 1 (stockLossC ζ η) γr -
      (stockLossS γh ζ η - 1) *
        ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
        (1 + γr + γr ^ 2) ^ 2| ≤
      (stockLossS γh ζ η - 1) ^ 2 * (1 + γr) / (1 + γr + γr ^ 2) ^ 2 :=
    abs_foldLossRatio_secondOrder_remainder_le_of_left
      hS0 zero_le_one hc0 hc1 hγr
  have hmain := abs_foldUpperMobius_sub_linear_sub_le
    (L := Real.log 2)
    (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (q₀ := foldLossRatio 1 (stockLossC ζ η) γr)
    (d := (stockLossS γh ζ η - 1) *
      ((γr + γr ^ 2) * (1 + γr) - stockLossC ζ η * γr ^ 2) /
      (1 + γr + γr ^ 2) ^ 2)
    (E := |stockLossS γh ζ η - 1| / γr)
    (F := (stockLossS γh ζ η - 1) ^ 2 * (1 + γr) /
      (1 + γr + γr ^ 2) ^ 2)
    hq0 hq₀0 hqle hq₀1 hδ hrem
  rw [abs_of_nonneg hlog] at hmain
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le
      (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  refine hmain.trans ?_
  have hS : |stockLossS γh ζ η - 1| ≤ (η / ζ) * γh ^ ζ :=
    abs_stockLossS_sub_one_le_gammah_pow hγh.le hζ hη.le
  have hsq : (stockLossS γh ζ η - 1) ^ 2 ≤ ((η / ζ) * γh ^ ζ) ^ 2 := by
    rw [← sq_abs (stockLossS γh ζ η - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hsqrt1 : Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀0.le hq₀1
    simpa using h
  have hsub : 0 < 1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) :=
    sub_pos.mpr hsqrt1
  have hcoef1 : 0 ≤ Real.log 2 *
      (1 + Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) /
      (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) ^ 3 *
        (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 3) := by
    apply div_nonneg
    · exact mul_nonneg hlog (by positivity)
    · exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (pow_nonneg hsub.le 3)
  have hcoef2 : 0 ≤ Real.log 2 /
      (Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr) *
        (1 - Real.sqrt (foldLossRatio 1 (stockLossC ζ η) γr)) ^ 2) := by
    apply div_nonneg hlog
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hcoef1
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact div_le_div_of_nonneg_right hS hγr.le
  · apply mul_le_mul_of_nonneg_left _ hcoef2
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hsq (by linarith)

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

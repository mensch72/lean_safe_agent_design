import Trial.Power.OwnReference.StockOwnFoldThresholdGammaRSecondOrder

/-!
# Threshold-level second-order expansions at large `γr`

The merged large-`γr` rate file bounds both own-reference fold thresholds to
their limits at order `1/γr`.  The merged second-order files supply the
quadratic Mobius remainders and the exact second-order expansion of the
pure-loss ratio.  This file combines the two: after subtracting the explicit
first-order term in `1/γr`, both fold-threshold errors are bounded by an
explicit constant over `γr ^ 2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

variable {L S c r : ℝ}

/-- The lower Mobius threshold map composed with the two-power ratio has an
explicit second-order expansion in `1/r` at large `r`. -/
lemma abs_foldLowerMobius_comp_gammaR_secondOrder_le
    (hL : 0 ≤ L) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hr : 1 ≤ r) :
    |foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
      L * (S - c) / (r * (Real.sqrt c * (1 + Real.sqrt c) ^ 2))| ≤
      (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 + Real.sqrt c) ^ 2) +
        L * (1 + 2 * Real.sqrt c) /
          (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hc0le : 0 ≤ c := hc0.le
  have hq0 : 0 ≤ foldLossRatio S c r :=
    foldLossRatio_nonneg hS0 hc0le hr0.le
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hden : 0 < Real.sqrt c * (1 + Real.sqrt c) ^ 2 := by positivity
  have hE2nonneg : 0 ≤ c * (1 - S) + S * |S - c| := by
    have h1 : 0 ≤ c * (1 - S) := mul_nonneg hc0le (by linarith)
    have h2 : 0 ≤ S * |S - c| := mul_nonneg hS0 (abs_nonneg _)
    linarith
  have hratio := abs_foldLossRatio_sub_stockLossC_le
    (S := S) (c := c) (r := r) hS0 hS1 hc0le hc1 hr
  have hrem := abs_foldLossRatio_gammaR_secondOrder_remainder_le
    (S := S) (c := c) (r := r) hS0 hS1 hc0le hc1.le hr
  have hmob := abs_foldLowerMobius_secondOrder_remainder_le
    (L := L) (q := foldLossRatio S c r) (q₀ := c) hq0 hc0
  simp only [abs_of_nonneg hL] at hmob
  have hsq : |foldLossRatio S c r - c| ^ 2 ≤
      (1 - c + |S - c|) ^ 2 / r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hratio 2
    rwa [div_pow] at h
  have hid : foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
      L * (S - c) / (r * (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) =
      -(L * (foldLossRatio S c r - c - (S - c) / r) /
          (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) +
        (foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
          L * (foldLossRatio S c r - c) /
            (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) := by
    field_simp [hr0.ne', hden.ne']
    ring
  rw [hid]
  calc
    |-(L * (foldLossRatio S c r - c - (S - c) / r) /
          (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) +
        (foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
          L * (foldLossRatio S c r - c) /
            (Real.sqrt c * (1 + Real.sqrt c) ^ 2))|
        ≤ |L * (foldLossRatio S c r - c - (S - c) / r) /
            (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| +
          |foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
            L * (foldLossRatio S c r - c) /
              (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| := by
          calc
            |-(L * (foldLossRatio S c r - c - (S - c) / r) /
                  (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) +
                (foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
                  L * (foldLossRatio S c r - c) /
                    (Real.sqrt c * (1 + Real.sqrt c) ^ 2))|
                ≤ |-(L * (foldLossRatio S c r - c - (S - c) / r) /
                    (Real.sqrt c * (1 + Real.sqrt c) ^ 2))| +
                  |foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
                    L * (foldLossRatio S c r - c) /
                      (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| := abs_add_le _ _
            _ = |L * (foldLossRatio S c r - c - (S - c) / r) /
                  (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| +
                |foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
                  L * (foldLossRatio S c r - c) /
                    (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| := by rw [abs_neg]
    _ ≤ (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) / r ^ 2 +
        (L * (1 + 2 * Real.sqrt c) /
          (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
      apply add_le_add
      · have h1 : |L * (foldLossRatio S c r - c - (S - c) / r) /
            (Real.sqrt c * (1 + Real.sqrt c) ^ 2)| =
            L * |foldLossRatio S c r - c - (S - c) / r| /
              (Real.sqrt c * (1 + Real.sqrt c) ^ 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg hL, abs_of_pos hden]
        rw [h1]
        calc
          L * |foldLossRatio S c r - c - (S - c) / r| /
              (Real.sqrt c * (1 + Real.sqrt c) ^ 2)
              ≤ L * ((c * (1 - S) + S * |S - c|) / r ^ 2) /
                  (Real.sqrt c * (1 + Real.sqrt c) ^ 2) := by
            apply div_le_div_of_nonneg_right _ hden.le
            apply mul_le_mul_of_nonneg_left hrem hL
          _ = (L * (c * (1 - S) + S * |S - c|) /
                (Real.sqrt c * (1 + Real.sqrt c) ^ 2)) / r ^ 2 := by
            field_simp [hr0.ne', hden.ne']
      · calc
          |foldLowerMobius L (foldLossRatio S c r) - foldLowerMobius L c +
              L * (foldLossRatio S c r - c) /
                (Real.sqrt c * (1 + Real.sqrt c) ^ 2)|
              ≤ L * (1 + 2 * Real.sqrt c) /
                  (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
                  (foldLossRatio S c r - c) ^ 2 := hmob
          _ = L * (1 + 2 * Real.sqrt c) /
                  (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
                  |foldLossRatio S c r - c| ^ 2 := by
            rw [sq_abs]
          _ ≤ L * (1 + 2 * Real.sqrt c) /
                  (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
                  ((1 - c + |S - c|) ^ 2 / r ^ 2) := by
            apply mul_le_mul_of_nonneg_left hsq
            positivity
          _ = (L * (1 + 2 * Real.sqrt c) /
                (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
                (1 - c + |S - c|) ^ 2) / r ^ 2 := by
            field_simp [hr0.ne']
    _ = (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 + Real.sqrt c) ^ 2) +
        L * (1 + 2 * Real.sqrt c) /
          (Real.sqrt c ^ 3 * (1 + Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
      field_simp [hr0.ne']

/-- The upper Mobius threshold map composed with the two-power ratio has an
explicit second-order expansion in `1/r` for `r ≥ 2`. -/
lemma abs_foldUpperMobius_comp_gammaR_secondOrder_le
    (hL : 0 ≤ L) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hr : 2 ≤ r) :
    |foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
      L * (S - c) / (r * (Real.sqrt c * (1 - Real.sqrt c) ^ 2))| ≤
      (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 - Real.sqrt c) ^ 2) +
        L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
          (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hc0le : 0 ≤ c := hc0.le
  have hq0 : 0 ≤ foldLossRatio S c r :=
    foldLossRatio_nonneg hS0 hc0le hr0.le
  have hc1le : c ≤ 1 := hc1.le
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc1 : Real.sqrt c < 1 := by
    have h := Real.sqrt_lt_sqrt hc0le hc1
    simpa using h
  have hden : 0 < Real.sqrt c * (1 - Real.sqrt c) ^ 2 := by
    have : 0 < 1 - Real.sqrt c := by linarith
    positivity
  have hE2nonneg : 0 ≤ c * (1 - S) + S * |S - c| := by
    have h1 : 0 ≤ c * (1 - S) := mul_nonneg hc0le (by linarith)
    have h2 : 0 ≤ S * |S - c| := mul_nonneg hS0 (abs_nonneg _)
    linarith
  have hratio := abs_foldLossRatio_sub_stockLossC_le
    (S := S) (c := c) (r := r) hS0 hS1 hc0le hc1 hr1
  have hrem := abs_foldLossRatio_gammaR_secondOrder_remainder_le
    (S := S) (c := c) (r := r) hS0 hS1 hc0le hc1le hr1
  have hqle : foldLossRatio S c r ≤ (1 + c) / 2 :=
    foldLossRatio_le_half_add_of_two_le (S := S) (c := c) (r := r)
      hS0 hS1 hc1 hr
  have hq1lt : (1 + c) / 2 < 1 := by linarith
  have hmob := abs_foldUpperMobius_secondOrder_remainder_le_of_le
    (L := L) (q := foldLossRatio S c r) (q₀ := c) (q₁ := (1 + c) / 2)
    hq0 hc0 hqle hc1 hq1lt
  simp only [abs_of_nonneg hL] at hmob
  have hsq : |foldLossRatio S c r - c| ^ 2 ≤
      (1 - c + |S - c|) ^ 2 / r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hratio 2
    rwa [div_pow] at h
  have hid : foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
      L * (S - c) / (r * (Real.sqrt c * (1 - Real.sqrt c) ^ 2)) =
      L * (foldLossRatio S c r - c - (S - c) / r) /
          (Real.sqrt c * (1 - Real.sqrt c) ^ 2) +
        (foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
          L * (foldLossRatio S c r - c) /
            (Real.sqrt c * (1 - Real.sqrt c) ^ 2)) := by
    field_simp [hr0.ne', hden.ne']
    ring
  rw [hid]
  calc
    |L * (foldLossRatio S c r - c - (S - c) / r) /
          (Real.sqrt c * (1 - Real.sqrt c) ^ 2) +
        (foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
          L * (foldLossRatio S c r - c) /
            (Real.sqrt c * (1 - Real.sqrt c) ^ 2))|
        ≤ |L * (foldLossRatio S c r - c - (S - c) / r) /
            (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| +
          |foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
            L * (foldLossRatio S c r - c) /
              (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| := by
          calc
            |L * (foldLossRatio S c r - c - (S - c) / r) /
                  (Real.sqrt c * (1 - Real.sqrt c) ^ 2) +
                (foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
                  L * (foldLossRatio S c r - c) /
                    (Real.sqrt c * (1 - Real.sqrt c) ^ 2))|
                ≤ |L * (foldLossRatio S c r - c - (S - c) / r) /
                    (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| +
                  |foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
                    L * (foldLossRatio S c r - c) /
                      (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| := abs_add_le _ _
            _ = |L * (foldLossRatio S c r - c - (S - c) / r) /
                  (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| +
                |foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
                  L * (foldLossRatio S c r - c) /
                    (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| := rfl
    _ ≤ (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 - Real.sqrt c) ^ 2)) / r ^ 2 +
        (L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
          (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
      apply add_le_add
      · have h1 : |L * (foldLossRatio S c r - c - (S - c) / r) /
            (Real.sqrt c * (1 - Real.sqrt c) ^ 2)| =
            L * |foldLossRatio S c r - c - (S - c) / r| /
              (Real.sqrt c * (1 - Real.sqrt c) ^ 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg hL, abs_of_pos hden]
        rw [h1]
        calc
          L * |foldLossRatio S c r - c - (S - c) / r| /
              (Real.sqrt c * (1 - Real.sqrt c) ^ 2)
              ≤ L * ((c * (1 - S) + S * |S - c|) / r ^ 2) /
                  (Real.sqrt c * (1 - Real.sqrt c) ^ 2) := by
            apply div_le_div_of_nonneg_right _ hden.le
            apply mul_le_mul_of_nonneg_left hrem hL
          _ = (L * (c * (1 - S) + S * |S - c|) /
                (Real.sqrt c * (1 - Real.sqrt c) ^ 2)) / r ^ 2 := by
            field_simp [hr0.ne', hden.ne']
      · calc
          |foldUpperMobius L (foldLossRatio S c r) - foldUpperMobius L c -
              L * (foldLossRatio S c r - c) /
                (Real.sqrt c * (1 - Real.sqrt c) ^ 2)|
              ≤ L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
                  (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
                  (foldLossRatio S c r - c) ^ 2 := hmob
          _ = L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
                  (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
                  |foldLossRatio S c r - c| ^ 2 := by
            rw [sq_abs]
          _ ≤ L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
                  (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
                  ((1 - c + |S - c|) ^ 2 / r ^ 2) := by
            have hq1 : Real.sqrt ((1 + c) / 2) < 1 := by
              have h1 : (1 + c) / 2 < 1 := by linarith
              have h0 : 0 ≤ (1 + c) / 2 := by linarith
              simpa using Real.sqrt_lt_sqrt h0 h1
            have hnum : 0 ≤ 2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c := by
              have h2 : 0 < 1 - Real.sqrt ((1 + c) / 2) := by linarith
              positivity
            have hcoef : 0 ≤ L *
                (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
                (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) := by
              apply div_nonneg (mul_nonneg hL hnum)
              have h2 : 0 < 1 - Real.sqrt c := by linarith
              positivity
            exact mul_le_mul_of_nonneg_left hsq hcoef
          _ = (L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
                (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
                (1 - c + |S - c|) ^ 2) / r ^ 2 := by
            field_simp [hr0.ne']
    _ = (L * (c * (1 - S) + S * |S - c|) /
          (Real.sqrt c * (1 - Real.sqrt c) ^ 2) +
        L * (2 / (1 - Real.sqrt ((1 + c) / 2)) + 1 / Real.sqrt c) /
          (Real.sqrt c ^ 2 * (1 - Real.sqrt c) ^ 2) *
          (1 - c + |S - c|) ^ 2) / r ^ 2 := by
      field_simp [hr0.ne']

/-- Explicit threshold-level second-order expansion of the lower own-reference
fold threshold at large `γr`: after subtracting the first-order `1/γr` term,
the error is bounded by `K / γr²`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_gammaR_secondOrder_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 1 ≤ γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
        Real.log 2 * (1 - Real.sqrt (stockLossC ζ η)) /
          (1 + Real.sqrt (stockLossC ζ η)) +
        Real.log 2 * (stockLossS γh ζ η - stockLossC ζ η) /
          (γr * (Real.sqrt (stockLossC ζ η) *
            (1 + Real.sqrt (stockLossC ζ η)) ^ 2))| ≤
      (Real.log 2 *
          (stockLossC ζ η * (1 - stockLossS γh ζ η) +
            stockLossS γh ζ η * |stockLossS γh ζ η - stockLossC ζ η|) /
          (Real.sqrt (stockLossC ζ η) *
            (1 + Real.sqrt (stockLossC ζ η)) ^ 2) +
        Real.log 2 * (1 + 2 * Real.sqrt (stockLossC ζ η)) /
          (Real.sqrt (stockLossC ζ η) ^ 3 *
            (1 + Real.sqrt (stockLossC ζ η)) ^ 2) *
          (1 - stockLossC ζ η +
            |stockLossS γh ζ η - stockLossC ζ η|) ^ 2) / γr ^ 2 := by
  have hγr0 : 0 < γr := zero_lt_one.trans_le hγr
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 := (stockLossS_lt_one hγh hθ).le
  have hc0 : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr0.le).le
      (stockUseLoss_pos hγh.le hγr0.le),
    stockOwnLossRatio_eq_foldLossRatio]
  exact abs_foldLowerMobius_comp_gammaR_secondOrder_le
    (L := Real.log 2) (Real.log_pos (by norm_num)).le
    hS0 hS1 hc0 hc1 hγr

/-- Explicit threshold-level second-order expansion of the upper own-reference
fold threshold at large `γr`: after subtracting the first-order `1/γr` term,
the error is bounded by `K / γr²`. -/
theorem abs_stockOwnFoldStrengthThreshold_gammaR_secondOrder_le
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 2 ≤ γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
        Real.log 2 * (1 + Real.sqrt (stockLossC ζ η)) /
          (1 - Real.sqrt (stockLossC ζ η)) -
        Real.log 2 * (stockLossS γh ζ η - stockLossC ζ η) /
          (γr * (Real.sqrt (stockLossC ζ η) *
            (1 - Real.sqrt (stockLossC ζ η)) ^ 2))| ≤
      (Real.log 2 *
          (stockLossC ζ η * (1 - stockLossS γh ζ η) +
            stockLossS γh ζ η * |stockLossS γh ζ η - stockLossC ζ η|) /
          (Real.sqrt (stockLossC ζ η) *
            (1 - Real.sqrt (stockLossC ζ η)) ^ 2) +
        Real.log 2 *
          (2 / (1 - Real.sqrt ((1 + stockLossC ζ η) / 2)) +
            1 / Real.sqrt (stockLossC ζ η)) /
          (Real.sqrt (stockLossC ζ η) ^ 2 *
            (1 - Real.sqrt (stockLossC ζ η)) ^ 2) *
          (1 - stockLossC ζ η +
            |stockLossS γh ζ η - stockLossC ζ η|) ^ 2) / γr ^ 2 := by
  have hγr0 : 0 < γr := by linarith
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 := (stockLossS_lt_one hγh hθ).le
  have hc0 : 0 < stockLossC ζ η := stockLossC_pos ζ η
  have hc1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr0.le).le
      (stockUseLoss_pos hγh.le hγr0.le),
    stockOwnLossRatio_eq_foldLossRatio]
  exact abs_foldUpperMobius_comp_gammaR_secondOrder_le
    (L := Real.log 2) (Real.log_pos (by norm_num)).le
    hS0 hS1 hc0 hc1 hγr

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

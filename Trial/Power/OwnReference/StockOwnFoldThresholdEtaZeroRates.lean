import Trial.Power.OwnReference.StockOwnFoldThresholdBoundaryRates

/-!
# Explicit small-`η` rates for the own-reference fold thresholds

At the right boundary `η = 0` the two pure losses have the same positive
limit.  The lower threshold therefore tends to zero and the upper threshold
blows up.  This file quantifies both statements.  The key point is that the
loss-ratio gap is linear in `η`; the exact product identity for the two
thresholds then converts the lower-threshold estimate into a lower bound for
the upper threshold.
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

variable {L S S₀ c c₀ r E F q γh ζ γr η : ℝ}

/-! ## The loss-ratio gap -/

/-- The gap between one and the pure-loss ratio, as a single quotient. -/
lemma one_sub_foldLossRatio_eq (hD : S + r + r ^ 2 ≠ 0) :
    1 - foldLossRatio S c r =
      (r * (1 - S) + r ^ 2 * (1 - c)) / (S + r + r ^ 2) := by
  unfold foldLossRatio
  field_simp [hD]
  ring

/-- An error bound for the two negative powers gives an explicit bound for
the loss-ratio gap.  The right-hand side is independent of `S` and `c`. -/
lemma one_sub_foldLossRatio_le_of_error_bounds
    (hS : 0 ≤ S) (hS1 : S ≤ 1) (hc1 : c ≤ 1) (hr : 0 < r)
    (hSerr : 1 - S ≤ E) (hcerr : 1 - c ≤ F) :
    1 - foldLossRatio S c r ≤ (E + r * F) / (1 + r) := by
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS hr
  have hD₀ : 0 < r + r ^ 2 := by positivity
  have hnum₀ : 0 ≤ r * (1 - S) + r ^ 2 * (1 - c) := by
    have hS' : 0 ≤ 1 - S := sub_nonneg.mpr hS1
    have hc' : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    positivity
  have hnum : r * (1 - S) + r ^ 2 * (1 - c) ≤ r * E + r ^ 2 * F := by
    calc
      r * (1 - S) + r ^ 2 * (1 - c) ≤ r * E + r ^ 2 * (1 - c) :=
        add_le_add (mul_le_mul_of_nonneg_left hSerr hr.le) le_rfl
      _ ≤ r * E + r ^ 2 * F :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcerr (sq_nonneg r))
  have hden : r + r ^ 2 ≤ S + r + r ^ 2 := by linarith
  rw [one_sub_foldLossRatio_eq hD.ne']
  calc
    (r * (1 - S) + r ^ 2 * (1 - c)) / (S + r + r ^ 2) ≤
        (r * (1 - S) + r ^ 2 * (1 - c)) / (r + r ^ 2) :=
      div_le_div_of_nonneg_left hnum₀ hD₀ hden
    _ ≤ (r * E + r ^ 2 * F) / (r + r ^ 2) :=
      div_le_div_of_nonneg_right hnum hD₀.le
    _ = (E + r * F) / (1 + r) := by
      field_simp [hr.ne']

/-- At small positive `η`, the stock loss-ratio gap is at most
`(η / ζ) * (γh ^ ζ + 1)`. -/
lemma one_sub_foldLossRatio_stock_eta_zero_right_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    1 - foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      (η / ζ) * (γh ^ ζ + 1) := by
  have hθ : 0 ≤ η / ζ := (div_pos hη hζ).le
  have hS₀ : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 :=
    stockLossS_le_one_of_nonneg hγh.le hθ
  have hC1 : stockLossC ζ η ≤ 1 := stockLossC_le_one_of_nonneg hθ
  have h := one_sub_foldLossRatio_le_of_error_bounds
    (S := stockLossS γh ζ η) (c := stockLossC ζ η) (r := γr)
    (E := (η / ζ) * γh ^ ζ) (F := η / ζ)
    hS₀ hS1 hC1 hγr
    (one_sub_stockLossS_le_gammah_pow hγh.le hζ hη.le)
    (one_sub_stockLossC_le hζ hη.le)
  have hA : 0 ≤ γh ^ ζ := Real.rpow_nonneg hγh.le ζ
  have hden : 0 < 1 + γr := by linarith
  calc
    1 - foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
        ((η / ζ) * γh ^ ζ + γr * (η / ζ)) / (1 + γr) := h
    _ = (η / ζ) * (γh ^ ζ + γr) / (1 + γr) := by ring
    _ ≤ (η / ζ) * (γh ^ ζ + 1) := by
      rw [div_le_iff₀ hden]
      have hAr : γh ^ ζ + γr ≤ (γh ^ ζ + 1) * (1 + γr) := by
        nlinarith [mul_nonneg hA hγr.le]
      convert mul_le_mul_of_nonneg_left hAr hθ using 1
      ring

/-! ## Möbius bounds near ratio one -/

/-- The lower Möbius expression is positive below ratio one. -/
lemma foldLowerMobius_pos_of_ratio_mem_Ico
    (hL : 0 < L) (hq₀ : 0 ≤ q) (hq1 : q < 1) :
    0 < foldLowerMobius L q := by
  have hs₀ : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀ hq1
    simpa using h
  unfold foldLowerMobius
  positivity

/-- The upper Möbius expression is positive below ratio one. -/
lemma foldUpperMobius_pos_of_ratio_mem_Ico
    (hL : 0 < L) (hq₀ : 0 ≤ q) (hq1 : q < 1) :
    0 < foldUpperMobius L q := by
  have hs₀ : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀ hq1
    simpa using h
  unfold foldUpperMobius
  positivity

/-- For `0 ≤ q ≤ 1` and nonnegative `L`, the lower Möbius expression is at
most `L * (1 - q)`.  This avoids taking another square root in the rate. -/
lemma foldLowerMobius_le_mul_one_sub
    (hL : 0 ≤ L) (hq₀ : 0 ≤ q) (hq1 : q ≤ 1) :
    foldLowerMobius L q ≤ L * (1 - q) := by
  have hs₀ : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q ≤ 1 := by
    have h := Real.sqrt_le_sqrt hq1
    simpa using h
  have hqs : q ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt hq₀, mul_nonneg hs₀ (sub_nonneg.mpr hs1)]
  have hnum : 0 ≤ L * (1 - Real.sqrt q) :=
    mul_nonneg hL (sub_nonneg.mpr hs1)
  unfold foldLowerMobius
  calc
    L * (1 - Real.sqrt q) / (1 + Real.sqrt q) ≤ L * (1 - Real.sqrt q) :=
      div_le_self hnum (by linarith)
    _ ≤ L * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) hL

/-! ## Explicit threshold rates at `η = 0` -/

/-- The lower fold threshold has an explicit linear-in-`η` upper bound at
the right zero boundary. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_eta_zero_right_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η| ≤
      Real.log 2 * ((η / ζ) * (γh ^ ζ + 1)) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS₀ : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 :=
    stockLossS_le_one_of_nonneg hγh.le hθ.le
  have hC₀ : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq₀ : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS₀ hC₀ hγr.le
  have hq1 : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr < 1 :=
    foldLossRatio_lt_one hS₀ hS1 hC1 hγr
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
    (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  rw [abs_of_pos (foldLowerMobius_pos_of_ratio_mem_Ico hL hq₀ hq1)]
  calc
    foldLowerMobius (Real.log 2)
        (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      Real.log 2 *
        (1 - foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) :=
      foldLowerMobius_le_mul_one_sub hL.le hq₀ hq1.le
    _ ≤ Real.log 2 * ((η / ζ) * (γh ^ ζ + 1)) :=
      mul_le_mul_of_nonneg_left
        (one_sub_foldLossRatio_stock_eta_zero_right_le hγh hζ hη hγr) hL.le

/-- The upper fold threshold blows up at least like the reciprocal of the
explicit linear error `(η / ζ) * (γh ^ ζ + 1)` as `η → 0⁺`. -/
theorem stockOwnFoldStrengthThreshold_eta_zero_right_lower_bound
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    Real.log 2 / ((η / ζ) * (γh ^ ζ + 1)) ≤
      stockOwnFoldStrengthThreshold γh ζ γr η := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγh ζ
  have hE : 0 < (η / ζ) * (γh ^ ζ + 1) := by positivity
  have hS₀ : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hS1 : stockLossS γh ζ η ≤ 1 :=
    stockLossS_le_one_of_nonneg hγh.le hθ.le
  have hC₀ : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hq₀ : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS₀ hC₀ hγr.le
  have hq1 : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr < 1 :=
    foldLossRatio_lt_one hS₀ hS1 hC1 hγr
  have hlower₀ : 0 < stockOwnFoldLowerStrengthThreshold γh ζ γr η := by
    rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
      stockOwnLossRatio_eq_foldLossRatio]
    exact foldLowerMobius_pos_of_ratio_mem_Ico hL hq₀ hq1
  have hupper₀ : 0 < stockOwnFoldStrengthThreshold γh ζ γr η := by
    rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
      stockOwnLossRatio_eq_foldLossRatio]
    exact foldUpperMobius_pos_of_ratio_mem_Ico hL hq₀ hq1
  have hlower := abs_stockOwnFoldLowerStrengthThreshold_eta_zero_right_le hγh hζ hη hγr
  rw [abs_of_pos hlower₀] at hlower
  have hprod := stockOwnFoldStrengthThreshold_mul_lower hγh hθ hγr
  have hscaled : (Real.log 2) ^ 2 ≤
      stockOwnFoldStrengthThreshold γh ζ γr η *
        (Real.log 2 * ((η / ζ) * (γh ^ ζ + 1))) := by
    calc
      (Real.log 2) ^ 2 =
          stockOwnFoldStrengthThreshold γh ζ γr η *
            stockOwnFoldLowerStrengthThreshold γh ζ γr η := hprod.symm
      _ ≤ stockOwnFoldStrengthThreshold γh ζ γr η *
            (Real.log 2 * ((η / ζ) * (γh ^ ζ + 1))) :=
        mul_le_mul_of_nonneg_left hlower hupper₀.le
  rw [div_le_iff₀ hE]
  apply le_of_mul_le_mul_right ?_ hL
  convert hscaled using 1 <;> ring

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

import Trial.Power.OwnReference.StockOwnFoldThresholdEndpointRates

/-!
# Explicit large-`η` rates for the own-reference fold thresholds

The qualitative limits of both thresholds to `log 2` are proved in
`StockOwnFoldThresholdContinuity.lean`.  Here both negative stock powers are
made quantitative.  If `S = stockLossS` and `C = stockLossC`, the loss ratio is
bounded by `S / γr + C * (γr / (1 + γr))`.  Taking square roots gives an
explicit sum of two powers with exponent `-(η / (2 * ζ))`, which in turn bounds
the errors of both fold thresholds from their common limit `log 2`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open Filter Set
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.EtaInfinity

variable {γh ζ γr η L q a b A : ℝ}

/-- An explicit upper bound for the pure-loss ratio at large `η`. -/
noncomputable def stockEtaLossRatioBound (γh ζ γr η : ℝ) : ℝ :=
  stockLossS γh ζ η / γr + stockLossC ζ η * (γr / (1 + γr))

/-- An explicit upper bound for the square root of the pure-loss ratio.
Both summands decay with exponent `-(η / (2 * ζ))`. -/
noncomputable def stockEtaSqrtRatioBound (γh ζ γr η : ℝ) : ℝ :=
  (stockStartCount γh ζ) ^ (-(η / (2 * ζ))) / Real.sqrt γr +
    (2 : ℝ) ^ (-(η / (2 * ζ))) * Real.sqrt (γr / (1 + γr))

/-- The square root of a negative power is the power with half the exponent. -/
lemma sqrt_rpow_neg_div_eq_two_mul {A η ζ : ℝ} (hA : 0 < A) :
    Real.sqrt (A ^ (-(η / ζ))) = A ^ (-(η / (2 * ζ))) := by
  rw [show Real.sqrt (A ^ (-(η / ζ))) = (A ^ (-(η / ζ))) ^ (1 / 2 : ℝ) by
    rw [Real.sqrt_eq_rpow]]
  rw [← Real.rpow_mul hA.le]
  congr 1
  ring

/-- The square root of the first stock power, with its exponent made explicit. -/
lemma sqrt_stockLossS_eq (hγh : 0 ≤ γh) (ζ η : ℝ) :
    Real.sqrt (stockLossS γh ζ η) =
      (stockStartCount γh ζ) ^ (-(η / (2 * ζ))) := by
  unfold stockLossS
  exact sqrt_rpow_neg_div_eq_two_mul (stockStartCount_pos hγh)

/-- The square root of the second stock power, with its exponent made explicit. -/
lemma sqrt_stockLossC_eq (ζ η : ℝ) :
    Real.sqrt (stockLossC ζ η) = (2 : ℝ) ^ (-(η / (2 * ζ))) := by
  unfold stockLossC
  exact sqrt_rpow_neg_div_eq_two_mul (by norm_num : (0 : ℝ) < 2)

/-- The first stock power tends to zero as `η → ∞`. -/
lemma tendsto_stockLossS_eta_atTop (hγh : 0 < γh) (hζ : 0 < ζ) :
    Tendsto (fun e : ℝ => stockLossS γh ζ e) atTop (𝓝 0) := by
  simpa only [stockLossS] using
    EtaInfinity.tendsto_stockStartCount_rpow_neg_eta_div_const_atTop hγh hζ

/-- The second stock power tends to zero as `η → ∞`. -/
lemma tendsto_stockLossC_eta_atTop (hζ : 0 < ζ) :
    Tendsto (fun e : ℝ => stockLossC ζ e) atTop (𝓝 0) := by
  simpa only [stockLossC] using
    EtaInfinity.tendsto_two_rpow_neg_eta_div_const_atTop hζ

/-- The explicit loss-ratio bound is nonnegative in the physical regime. -/
lemma stockEtaLossRatioBound_nonneg (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    0 ≤ stockEtaLossRatioBound γh ζ γr η := by
  have hS : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh).le
  have hC : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  unfold stockEtaLossRatioBound
  positivity

/-- The pure-loss ratio is at most the explicit two-power bound. -/
lemma foldLossRatio_le_stockEtaLossRatioBound (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      stockEtaLossRatioBound γh ζ γr η := by
  have hS : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh).le
  have hC : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hnum : 0 ≤ stockLossS γh ζ η * (1 + γr) + stockLossC ζ η * γr ^ 2 := by
    positivity
  have hden : 0 < γr + γr ^ 2 := by positivity
  unfold foldLossRatio
  calc
    (stockLossS γh ζ η * (1 + γr) + stockLossC ζ η * γr ^ 2) /
        (stockLossS γh ζ η + γr + γr ^ 2) ≤
      (stockLossS γh ζ η * (1 + γr) + stockLossC ζ η * γr ^ 2) /
        (γr + γr ^ 2) :=
      div_le_div_of_nonneg_left hnum hden (by linarith)
    _ = stockEtaLossRatioBound γh ζ γr η := by
      unfold stockEtaLossRatioBound
      field_simp [hγr.ne', show 1 + γr ≠ 0 by linarith,
        show γr + γr ^ 2 ≠ 0 by positivity]

/-- Absolute error of the pure-loss ratio from its large-`η` limit zero. -/
lemma abs_foldLossRatio_stock_eta_atTop_le (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr| ≤
      stockEtaLossRatioBound γh ζ γr η := by
  rw [abs_of_nonneg (foldLossRatio_nonneg (stockLossS_pos hγh).le
    (stockLossC_pos ζ η).le hγr.le)]
  exact foldLossRatio_le_stockEtaLossRatioBound hγh hγr

/-- The explicit loss-ratio bound tends to zero as `η → ∞`. -/
lemma tendsto_stockEtaLossRatioBound_eta_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) (γr : ℝ) :
    Tendsto (fun e : ℝ => stockEtaLossRatioBound γh ζ γr e) atTop (𝓝 0) := by
  have hS := (tendsto_stockLossS_eta_atTop hγh hζ).div_const γr
  have hC := (tendsto_stockLossC_eta_atTop hζ).mul_const (γr / (1 + γr))
  simpa only [stockEtaLossRatioBound, zero_div, zero_mul, zero_add] using hS.add hC

/-- Square root of a sum is at most the sum of the square roots. -/
lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The explicit square-root ratio bound is nonnegative in the physical regime. -/
lemma stockEtaSqrtRatioBound_nonneg (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    0 ≤ stockEtaSqrtRatioBound γh ζ γr η := by
  have hA : 0 ≤ stockStartCount γh ζ := (stockStartCount_pos hγh).le
  unfold stockEtaSqrtRatioBound
  positivity

/-- The square root of the explicit loss-ratio bound is at most the sum of the
two explicitly decaying powers. -/
lemma sqrt_stockEtaLossRatioBound_le (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    Real.sqrt (stockEtaLossRatioBound γh ζ γr η) ≤
      stockEtaSqrtRatioBound γh ζ γr η := by
  have hS : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh).le
  have hC : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  unfold stockEtaLossRatioBound
  calc
    Real.sqrt (stockLossS γh ζ η / γr + stockLossC ζ η * (γr / (1 + γr))) ≤
        Real.sqrt (stockLossS γh ζ η / γr) +
          Real.sqrt (stockLossC ζ η * (γr / (1 + γr))) :=
      sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
    _ = stockEtaSqrtRatioBound γh ζ γr η := by
      unfold stockEtaSqrtRatioBound
      rw [Real.sqrt_div (stockLossS_pos hγh).le,
        Real.sqrt_mul (stockLossC_pos ζ η).le,
        sqrt_stockLossS_eq hγh, sqrt_stockLossC_eq]

/-- The square root of the stock loss ratio is bounded by the explicit sum of
two powers with exponent `-(η / (2 * ζ))`. -/
lemma sqrt_foldLossRatio_stock_le_stockEtaSqrtRatioBound
    (hγh : 0 ≤ γh) (hγr : 0 < γr) :
    Real.sqrt (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      stockEtaSqrtRatioBound γh ζ γr η :=
  (Real.sqrt_le_sqrt (foldLossRatio_le_stockEtaLossRatioBound hγh hγr)).trans
    (sqrt_stockEtaLossRatioBound_le hγh hγr)

set_option maxHeartbeats 800000 in
/-- The explicit square-root ratio bound tends to zero as `η → ∞`. -/
lemma tendsto_stockEtaSqrtRatioBound_eta_atTop
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    Tendsto (fun e : ℝ => stockEtaSqrtRatioBound γh ζ γr e) atTop (𝓝 0) := by
  have hζ2 : 0 < 2 * ζ := by positivity
  have hS : Tendsto
      (fun e : ℝ => (stockStartCount γh ζ) ^ (-(e / (2 * ζ))) / Real.sqrt γr)
      atTop (𝓝 (0 / Real.sqrt γr)) := by
    have hcomp := (EtaInfinity.tendsto_stockStartCount_rpow_neg_eta_div_const_atTop
      (γh := γh) (ζ := ζ) hγh hζ).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hcomp' : Tendsto (fun e : ℝ => (stockStartCount γh ζ) ^ (-(e / (2 * ζ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_div, id_eq] using hcomp
    exact hcomp'.div_const (Real.sqrt γr)
  have hC : Tendsto
      (fun e : ℝ => (2 : ℝ) ^ (-(e / (2 * ζ))) * Real.sqrt (γr / (1 + γr)))
      atTop (𝓝 (0 * Real.sqrt (γr / (1 + γr)))) :=
    (EtaInfinity.tendsto_two_rpow_neg_eta_div_const_atTop
      (ζ := 2 * ζ) hζ2).mul_const (Real.sqrt (γr / (1 + γr)))
  simpa only [stockEtaSqrtRatioBound, zero_div, zero_mul, zero_add] using hS.add hC

/-- Eventually the explicit square-root ratio bound is at most `1 / 2`. -/
lemma eventually_stockEtaSqrtRatioBound_le_half
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    ∀ᶠ e : ℝ in atTop, stockEtaSqrtRatioBound γh ζ γr e ≤ 1 / 2 := by
  filter_upwards [(tendsto_stockEtaSqrtRatioBound_eta_atTop hγh hζ hγr).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with e he
  exact he.le

/-- Error of the lower Möbius expression from its value at ratio zero. -/
lemma abs_foldLowerMobius_sub_zero_le (L q : ℝ) :
    |foldLowerMobius L q - L| ≤ 2 * |L| * Real.sqrt q := by
  have h := abs_foldLowerMobius_sub_le (L := L) (s := Real.sqrt q) (t := 0)
    (Real.sqrt_nonneg q) le_rfl
  simpa [foldLowerMobius, abs_of_nonneg (Real.sqrt_nonneg q)] using h

/-- Error of the upper Möbius expression from its value at ratio zero, on the
square-root box `sqrt q ≤ 1 / 2`. -/
lemma abs_foldUpperMobius_sub_zero_le_of_sqrt_le_half {L q : ℝ}
    (hq : Real.sqrt q ≤ 1 / 2) :
    |foldUpperMobius L q - L| ≤ 8 * |L| * Real.sqrt q := by
  have h := abs_foldUpperMobius_sub_le (L := L) (s := Real.sqrt q) (t := 0)
    (r := 1 / 2) hq (by norm_num) (by norm_num)
  norm_num [foldUpperMobius, abs_of_nonneg (Real.sqrt_nonneg q)] at h ⊢
  have h' : 2 * |L| / (1 / 4 : ℝ) * Real.sqrt q = 8 * |L| * Real.sqrt q := by ring
  rw [h'] at h
  exact h

/-- Explicit large-`η` error bound for the lower fold threshold.  The right-hand
side is a sum of two powers decaying with exponent `-(η / (2 * ζ))`. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_eta_atTop_sub_log_two_le
    (hγh : 0 < γh) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η - Real.log 2| ≤
      2 * Real.log 2 * stockEtaSqrtRatioBound γh ζ γr η := by
  rw [stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
    (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hmob := abs_foldLowerMobius_sub_zero_le (Real.log 2)
    (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hsqrt : Real.sqrt
      (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      stockEtaSqrtRatioBound γh ζ γr η :=
    sqrt_foldLossRatio_stock_le_stockEtaSqrtRatioBound
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh.le hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- Explicit large-`η` error bound for the upper fold threshold once the
explicit square-root ratio bound is at most `1 / 2`. -/
theorem abs_stockOwnFoldStrengthThreshold_eta_atTop_sub_log_two_le_of_le_half
    (hγh : 0 < γh) (hγr : 0 < γr)
    (hbound : stockEtaSqrtRatioBound γh ζ γr η ≤ 1 / 2) :
    |stockOwnFoldStrengthThreshold γh ζ γr η - Real.log 2| ≤
      8 * Real.log 2 * stockEtaSqrtRatioBound γh ζ γr η := by
  rw [stockOwnFoldStrengthThreshold_eq_foldUpperMobius
    (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hsqrt : Real.sqrt
      (foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr) ≤
      stockEtaSqrtRatioBound γh ζ γr η :=
    sqrt_foldLossRatio_stock_le_stockEtaSqrtRatioBound
      (γh := γh) (ζ := ζ) (γr := γr) (η := η) hγh.le hγr
  have hmob := abs_foldUpperMobius_sub_zero_le_of_sqrt_le_half
    (L := Real.log 2) (q := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (hsqrt.trans hbound)
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  exact hmob.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- The explicit upper-threshold error estimate holds on an `atTop` tail. -/
theorem eventually_abs_stockOwnFoldStrengthThreshold_eta_atTop_sub_log_two_le
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) :
    ∀ᶠ e : ℝ in atTop,
      |stockOwnFoldStrengthThreshold γh ζ γr e - Real.log 2| ≤
        8 * Real.log 2 * stockEtaSqrtRatioBound γh ζ γr e := by
  filter_upwards [eventually_stockEtaSqrtRatioBound_le_half hγh hζ hγr] with e he
  exact abs_stockOwnFoldStrengthThreshold_eta_atTop_sub_log_two_le_of_le_half hγh hγr he

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

import Trial.Power.OwnReference.StockOwnFoldThresholdSharpenedRates
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

/-!
# Logarithmic sharp constants for own-reference boundary rates

The earlier stock-power estimates use `1 - A ^ (-θ) ≤ θ * (A - 1)`.
This file retains the sharper constant `θ * log A`, proves a matching
lower bound, and propagates the improvement to the large-`ζ` fold rates.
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

variable {A θ γh ζ γr η : ℝ}

/-- For `A ≥ 1` and `θ ≥ 0`, the negative power has the logarithmic
linear bound `1 - A ^ (-θ) ≤ θ * log A`.  This is sharper than the
previous bound with constant `A - 1`. -/
lemma one_sub_rpow_neg_le_mul_log {A θ : ℝ} (hA : 1 ≤ A) (_hθ : 0 ≤ θ) :
    1 - A ^ (-θ) ≤ θ * Real.log A := by
  have hA0 : 0 < A := by linarith
  have hexp : 1 - θ * Real.log A ≤ A ^ (-θ) := by
    calc
      1 - θ * Real.log A = (-(θ * Real.log A)) + 1 := by ring
      _ ≤ Real.exp (-(θ * Real.log A)) := Real.add_one_le_exp _
      _ = Real.exp (Real.log A * (-θ)) := by congr 1; ring
      _ = A ^ (-θ) := (Real.rpow_def_of_pos hA0 (-θ)).symm
  linarith

/-- A matching lower bound for the negative-power error.  Together with
`one_sub_rpow_neg_le_mul_log`, it shows that `log A` is the exact
first-order constant as `θ → 0⁺`. -/
lemma mul_log_div_one_add_mul_log_le_one_sub_rpow_neg
    {A θ : ℝ} (hA : 1 ≤ A) (hθ : 0 ≤ θ) :
    (θ * Real.log A) / (1 + θ * Real.log A) ≤ 1 - A ^ (-θ) := by
  have hA0 : 0 < A := by linarith
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hy : 0 ≤ θ * Real.log A := mul_nonneg hθ hlog
  have hden : 0 < 1 + θ * Real.log A := by linarith
  have hexp : 1 + θ * Real.log A ≤ Real.exp (θ * Real.log A) := by
    simpa only [add_comm] using Real.add_one_le_exp (θ * Real.log A)
  have hneg : Real.exp (-(θ * Real.log A)) * (1 + θ * Real.log A) ≤ 1 := by
    calc
      Real.exp (-(θ * Real.log A)) * (1 + θ * Real.log A) =
          (1 + θ * Real.log A) * Real.exp (-(θ * Real.log A)) := by ring
      _ ≤ Real.exp (θ * Real.log A) * Real.exp (-(θ * Real.log A)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hpow : A ^ (-θ) = Real.exp (-(θ * Real.log A)) := by
    rw [Real.rpow_def_of_pos hA0]
    congr 1
    ring
  rw [hpow, div_le_iff₀ hden]
  nlinarith

/-- The second stock power has the sharp logarithmic upper error bound. -/
lemma one_sub_stockLossC_le_log {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 ≤ η) :
    1 - stockLossC ζ η ≤ (η / ζ) * Real.log 2 := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  simpa only [stockLossC] using
    (one_sub_rpow_neg_le_mul_log (A := (2 : ℝ)) (θ := η / ζ) (by norm_num) hθ)

/-- The second stock power also has the matching logarithmic lower bound. -/
lemma mul_log_div_one_add_mul_log_le_one_sub_stockLossC
    {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 ≤ η) :
    ((η / ζ) * Real.log 2) / (1 + (η / ζ) * Real.log 2) ≤
      1 - stockLossC ζ η := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  simpa only [stockLossC] using
    (mul_log_div_one_add_mul_log_le_one_sub_rpow_neg
      (A := (2 : ℝ)) (θ := η / ζ) (by norm_num) hθ)

/-- Absolute logarithmic error bound for the second stock power. -/
lemma abs_stockLossC_sub_one_le_log {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 ≤ η) :
    |stockLossC ζ η - 1| ≤ (η / ζ) * Real.log 2 := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hC1)]
  exact one_sub_stockLossC_le_log hζ hη

/-- The first stock power has the logarithmic error bound with base
`stockStartCount`, rather than the weaker base-minus-one constant. -/
lemma one_sub_stockLossS_le_log {γh ζ η : ℝ}
    (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    1 - stockLossS γh ζ η ≤
      (η / ζ) * Real.log (stockStartCount γh ζ) := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hA : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith [Real.rpow_nonneg hγh ζ]
  simpa only [stockLossS] using
    (one_sub_rpow_neg_le_mul_log (A := stockStartCount γh ζ) (θ := η / ζ) hA hθ)

/-- The matching lower bound for the first stock power. -/
lemma mul_log_div_one_add_mul_log_le_one_sub_stockLossS
    {γh ζ η : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    ((η / ζ) * Real.log (stockStartCount γh ζ)) /
        (1 + (η / ζ) * Real.log (stockStartCount γh ζ)) ≤
      1 - stockLossS γh ζ η := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  have hA : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    linarith [Real.rpow_nonneg hγh ζ]
  simpa only [stockLossS] using
    (mul_log_div_one_add_mul_log_le_one_sub_rpow_neg
      (A := stockStartCount γh ζ) (θ := η / ζ) hA hθ)

/-- Uniform large-`ζ` error for the first stock power, with the sharp
constant `log 2` instead of `1`. -/
lemma abs_stockLossS_sub_stockZetaInfPower_le_log {γh ζ η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 ≤ η) :
    |stockLossS γh ζ η - stockZetaInfPower γh η| ≤
      (Real.log 2) * (η / ζ) := by
  have hθ : 0 ≤ η / ζ := div_nonneg hη hζ.le
  rcases le_total γh 1 with hγh1 | hγh1
  · have hS1 := stockLossS_le_one_of_nonneg (γh := γh) (ζ := ζ) (η := η)
      hγh.le hθ
    have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
    have hSC := stockLossC_le_stockLossS_of_le_one (γh := γh) (ζ := ζ) (η := η)
      hγh.le hγh1 hζ.le hθ
    have hC := one_sub_stockLossC_le_log (ζ := ζ) (η := η) hζ hη
    rw [stockZetaInfPower, max_eq_left hγh1, Real.one_rpow,
      abs_of_nonpos (sub_nonpos.mpr hS1)]
    linarith
  · have hs0 : 0 < stockZetaInfPower γh η := stockZetaInfPower_pos γh η
    have hs1 : stockZetaInfPower γh η ≤ 1 := by
      rw [stockZetaInfPower, max_eq_right hγh1]
      exact Real.rpow_le_one_of_one_le_of_nonpos hγh1 (neg_nonpos.mpr hη)
    have hSs := stockLossS_le_stockZetaInfPower_of_one_le hγh hγh1 hζ hη
    have hlow := stockZetaInfPower_mul_stockLossC_le_stockLossS_of_one_le
      hγh hγh1 hζ hη
    have hC1 := stockLossC_le_one_of_nonneg (ζ := ζ) (η := η) hθ
    have hC := one_sub_stockLossC_le_log (ζ := ζ) (η := η) hζ hη
    rw [abs_of_nonpos (sub_nonpos.mpr hSs)]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hC1),
      mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hC1)]

/-- Large-`ζ` loss-ratio error with the additional sharp factor `log 2`. -/
lemma abs_foldLossRatio_stock_zeta_atTop_le_log {γh ζ γr η : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) :
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
      foldLossRatio (stockZetaInfPower γh η) 1 γr| ≤
        (Real.log 2) * ((1 / γr + γr / (1 + γr)) * (η / ζ)) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hs0 : 0 ≤ stockZetaInfPower γh η := (stockZetaInfPower_pos γh η).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hC1 : stockLossC ζ η < 1 := stockLossC_lt_one hθ
  have hratio := abs_foldLossRatio_sub_le (S := stockLossS γh ζ η)
    (S₀ := stockZetaInfPower γh η) (c := stockLossC ζ η) (c₀ := 1) (r := γr)
    hS0 hs0 hC0 hC1 hγr
  have hS := abs_stockLossS_sub_stockZetaInfPower_le_log hγh hζ hη.le
  have hC := abs_stockLossC_sub_one_le_log (ζ := ζ) (η := η) hζ hη.le
  have hleft : |stockLossS γh ζ η - stockZetaInfPower γh η| / γr ≤
      ((Real.log 2) * (η / ζ)) / γr :=
    div_le_div_of_nonneg_right hS hγr.le
  have hright : (γr / (1 + γr)) * |stockLossC ζ η - 1| ≤
      (γr / (1 + γr)) * ((η / ζ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc
    |foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr -
        foldLossRatio (stockZetaInfPower γh η) 1 γr| ≤
        |stockLossS γh ζ η - stockZetaInfPower γh η| / γr +
          (γr / (1 + γr)) * |stockLossC ζ η - 1| := hratio
    _ ≤ ((Real.log 2) * (η / ζ)) / γr +
        (γr / (1 + γr)) * ((η / ζ) * Real.log 2) :=
      add_le_add hleft hright
    _ = (Real.log 2) * ((1 / γr + γr / (1 + γr)) * (η / ζ)) := by ring

/-- Sharpened large-`ζ` lower fold-threshold rate.  Besides retaining the
exact Möbius denominator, this has the new logarithmic factor `log 2`
in the stock-power error. -/
theorem abs_stockOwnFoldLowerStrengthThreshold_zeta_atTop_sub_limit_le_log
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldLowerStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 + Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)))) *
        ((Real.log 2) * ((1 / γr + γr / (1 + γr)) * (η / ζ))) := by
  rw [← foldLowerMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldLowerStrengthThreshold_eq_foldLowerMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hmob := abs_foldLowerMobius_sub_le_of_right_pos_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr) hq0 hqinf
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le_log hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- Sharpened large-`ζ` upper fold-threshold rate in the nondegenerate
regime `1 < γh`, with both the exact endpoint denominator and the new
logarithmic stock-power constant. -/
theorem abs_stockOwnFoldStrengthThreshold_zeta_atTop_sub_limit_le_of_one_lt_log
    {γh ζ γr η : ℝ} (hγh : 0 < γh) (hγh1 : 1 < γh) (hζ : 0 < ζ)
    (hη : 0 < η) (hγr : 0 < γr) :
    |stockOwnFoldStrengthThreshold γh ζ γr η -
      Real.log 2 *
        (Real.sqrt (stockZetaInfUseLoss γh γr η) +
          Real.sqrt (stockZetaInfHoldLoss γh γr η)) /
        (Real.sqrt (stockZetaInfUseLoss γh γr η) -
          Real.sqrt (stockZetaInfHoldLoss γh γr η))| ≤
      (2 * Real.log 2 /
        (Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) *
          (1 - Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr)) *
          min 1 (2 * (1 - Real.sqrt
            (foldLossRatio (stockZetaInfPower γh η) 1 γr))))) *
        ((Real.log 2) * ((1 / γr + γr / (1 + γr)) * (η / ζ))) := by
  rw [← foldUpperMobius_stockZetaInf_eq_radical hγr,
    stockOwnFoldStrengthThreshold_eq_foldUpperMobius
      (stockHoldLoss_pos hγh.le hγr.le).le (stockUseLoss_pos hγh.le hγr.le),
    stockOwnLossRatio_eq_foldLossRatio]
  have hS0 : 0 ≤ stockLossS γh ζ η := (stockLossS_pos hγh.le).le
  have hC0 : 0 ≤ stockLossC ζ η := (stockLossC_pos ζ η).le
  have hq0 : 0 ≤ foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr :=
    foldLossRatio_nonneg hS0 hC0 hγr.le
  have hqinf : 0 < foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stockZetaInf_pos (γh := γh) (η := η) hγr
  have hqle : foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr ≤
      foldLossRatio (stockZetaInfPower γh η) 1 γr :=
    foldLossRatio_stock_zeta_le_limit_of_one_lt hγh hγh1 hζ hη hγr
  have hqinf1 : foldLossRatio (stockZetaInfPower γh η) 1 γr < 1 :=
    foldLossRatio_stockZetaInf_lt_one_of_one_lt hγh1 hη hγr
  have hy1 : Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr) < 1 := by
    have h := Real.sqrt_lt_sqrt hqinf.le hqinf1
    simpa using h
  have hmin : 0 < min 1 (2 * (1 -
      Real.sqrt (foldLossRatio (stockZetaInfPower γh η) 1 γr))) :=
    lt_min zero_lt_one (by linarith)
  have hmob := abs_foldUpperMobius_sub_le_of_left_le_sharpened
    (L := Real.log 2) (a := foldLossRatio (stockLossS γh ζ η) (stockLossC ζ η) γr)
    (b := foldLossRatio (stockZetaInfPower γh η) 1 γr) hq0 hqinf hqle hqinf1
  rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hmob
  have hratio := abs_foldLossRatio_stock_zeta_atTop_le_log hγh hζ hη hγr
  exact hmob.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- An explicit second-order error bound for the normalized negative-power
error.  It gives both the first-order constant `log A` and an `O(θ)` error
for the normalized quotient. -/
lemma abs_one_sub_rpow_neg_div_sub_log_le {A θ : ℝ}
    (hA : 1 ≤ A) (hθ : 0 < θ) (hθlog : θ * Real.log A ≤ 1) :
    |(1 - A ^ (-θ)) / θ - Real.log A| ≤ θ * (Real.log A) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hnorm : ‖θ * Real.log (1 / A)‖ ≤ 1 := by
    calc
      ‖θ * Real.log (1 / A)‖ = θ * Real.log A := by
        rw [one_div, Real.log_inv, norm_mul, norm_neg,
          Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg hlog]
      _ ≤ 1 := hθlog
  have h := Real.norm_inv_mul_rpow_sub_one_sub_log_le
    (p := θ) (x := 1 / A) hθ (by positivity) hnorm
  have hpow : (1 / A) ^ θ = A ^ (-θ) := by
    rw [one_div, Real.rpow_neg_eq_inv_rpow]
  rw [hpow, one_div, Real.log_inv] at h
  have hleft : θ⁻¹ * (A ^ (-θ) - 1) - -Real.log A =
      -((1 - A ^ (-θ)) / θ - Real.log A) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hleft] at h
  simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg hlog] using h

/-- The exact first-order constant in the negative-power error is `log A`. -/
lemma tendsto_one_sub_rpow_neg_div_log {A : ℝ} (hA : 1 ≤ A) :
    Tendsto (fun θ : ℝ => (1 - A ^ (-θ)) / θ) (𝓝[>] 0) (𝓝 (Real.log A)) := by
  have hA0 : 0 < A := by linarith
  have hfun : (fun θ : ℝ => (1 - A ^ (-θ)) / θ) =
      (fun θ : ℝ => -(θ⁻¹ * ((1 / A) ^ θ - 1))) := by
    funext θ
    have hpow : (1 / A) ^ θ = A ^ (-θ) := by
      rw [one_div, Real.rpow_neg_eq_inv_rpow]
    rw [hpow]
    simp only [div_eq_mul_inv]
    ring
  rw [hfun]
  simpa only [one_div, Real.log_inv, neg_neg] using
    (tendsto_rpow_sub_one_log (x := 1 / A) (by positivity)).neg

/-- The logarithmic constant is strictly smaller than the constant `1`
used in the earlier large-`ζ` stock-power estimates. -/
lemma foldRates_log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)
  norm_num at h ⊢
  exact h

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

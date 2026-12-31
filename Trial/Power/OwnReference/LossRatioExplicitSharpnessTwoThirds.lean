import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# Equality refinements and a rational sharpness witness for the loss ratio

The exact square remainder for the optimal quadratic loss ratio shows that
 equality can occur only at its positive stationary point.  We specialise this
to `S = 2/3`, `c = 5/6`, where the peak is `γ = 2` and the sharp ratio is `1/4`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessTwoThirds

open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- For the exact optimal quadratic loss ratio, equality in its uniform bound
holds precisely at the positive stationary point. -/
theorem loss_gap_eq_optimalLossRatio_iff
    {S c γ : ℝ} (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c) :
    γ * (1 - S) + γ ^ 2 * (1 - c) =
        optimalLossRatio S c * (S * (1 + γ) + c * γ ^ 2) ↔
      γ = lossPeakGamma S c := by
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hcoef : 0 < optimalLossRatio S c * c - (1 - c) := by
    rw [optimalLossRatio_mul_c_sub hS hS1 hc hc1 hsc]
    exact div_pos hd hden
  have hid := optimalLossRatio_sub_gap_eq_sq hS hS1 hc hc1 hsc γ
  constructor
  · intro heq
    have hprod : (optimalLossRatio S c * c - (1 - c)) *
        (γ - lossPeakGamma S c) ^ 2 = 0 := by
      linarith
    have hsquare : (γ - lossPeakGamma S c) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hcoef)
    have hzero : γ - lossPeakGamma S c = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    exact (optimalLossRatio_mul_hold_eq hS hS1 hc hc1 hsc).symm

/-- Away from the positive stationary point, the exact optimal quadratic
loss-ratio bound is strict. -/
theorem loss_gap_lt_optimalLossRatio_of_ne
    {S c γ : ℝ} (hS : 0 < S) (hS1 : S < 1)
    (hc : 0 < c) (hc1 : c < 1) (hsc : S < c)
    (hγ : γ ≠ lossPeakGamma S c) :
    γ * (1 - S) + γ ^ 2 * (1 - c) <
      optimalLossRatio S c * (S * (1 + γ) + c * γ ^ 2) := by
  have hden := optimalLossRatio_denom_pos hS hS1 hc hc1 hsc
  have hd : 0 < c - S := sub_pos.mpr hsc
  have hcoef : 0 < optimalLossRatio S c * c - (1 - c) := by
    rw [optimalLossRatio_mul_c_sub hS hS1 hc hc1 hsc]
    exact div_pos hd hden
  have hsquare : 0 < (γ - lossPeakGamma S c) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  have hprod : 0 < (optimalLossRatio S c * c - (1 - c)) *
      (γ - lossPeakGamma S c) ^ 2 := mul_pos hcoef hsquare
  have hid := optimalLossRatio_sub_gap_eq_sq hS hS1 hc hc1 hsc γ
  linarith

/-- The positive stationary point for `S = 2/3`, `c = 5/6` is exactly two. -/
theorem lossPeakGamma_two_thirds_five_sixths :
    lossPeakGamma (2 / 3) (5 / 6) = 2 := by
  have hsqrt : Real.sqrt (4 / 81 : ℝ) = 2 / 9 := by
    rw [show (4 / 81 : ℝ) = (2 / 9) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for `S = 2/3`, `c = 5/6` is `1/4`. -/
theorem optimalLossRatio_two_thirds_five_sixths :
    optimalLossRatio (2 / 3) (5 / 6) = 1 / 4 := by
  rw [optimalLossRatio, lossPeakGamma_two_thirds_five_sixths]
  norm_num

/-- The combined uniform loss ratio agrees with this explicit value. -/
theorem uniformLossRatio_two_thirds_five_sixths :
    uniformLossRatio (2 / 3) (5 / 6) = 1 / 4 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (2 / 3 : ℝ) < 5 / 6),
    optimalLossRatio_two_thirds_five_sixths]

/-- At `γ = 2`, the quadratic loss ratio attains the value `1/4`. -/
theorem quadraticLossRatio_two_thirds_five_sixths_two :
    quadraticLossRatio (2 / 3) (5 / 6) 2 = 1 / 4 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this rational instance. -/
theorem optimalLossRatio_sub_gap_two_thirds_five_sixths (γ : ℝ) :
    (1 / 4 : ℝ) * ((2 / 3) * (1 + γ) + (5 / 6) * γ ^ 2) -
        (γ * (1 - 2 / 3) + γ ^ 2 * (1 - 5 / 6)) =
      (1 / 24 : ℝ) * (γ - 2) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_one_quarter_two_thirds_five_sixths (γ : ℝ) :
    γ * (1 - 2 / 3) + γ ^ 2 * (1 - 5 / 6) ≤
      (1 / 4 : ℝ) * ((2 / 3) * (1 + γ) + (5 / 6) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_two_thirds_five_sixths γ
  nlinarith [sq_nonneg (γ - 2)]

/-- Equality in the explicit bound holds exactly at `γ = 2`. -/
theorem loss_gap_eq_one_quarter_iff_two_thirds_five_sixths {γ : ℝ} :
    γ * (1 - 2 / 3) + γ ^ 2 * (1 - 5 / 6) =
        (1 / 4 : ℝ) * ((2 / 3) * (1 + γ) + (5 / 6) * γ ^ 2) ↔ γ = 2 := by
  have h := optimalLossRatio_sub_gap_two_thirds_five_sixths γ
  constructor
  · intro heq
    have hsquare : (γ - 2) ^ 2 = 0 := by nlinarith
    have hzero : γ - 2 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- Away from the peak the quarter bound is strict. -/
theorem loss_gap_lt_one_quarter_of_ne_two_two_thirds_five_sixths {γ : ℝ}
    (hγ : γ ≠ 2) :
    γ * (1 - 2 / 3) + γ ^ 2 * (1 - 5 / 6) <
      (1 / 4 : ℝ) * ((2 / 3) * (1 + γ) + (5 / 6) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_two_thirds_five_sixths γ
  have hsquare : 0 < (γ - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  nlinarith

/-- No constant below `1/4` bounds this quadratic loss gap uniformly. -/
theorem one_quarter_le_of_forall_loss_gap_bound_two_thirds_five_sixths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 2 / 3) + γ ^ 2 * (1 - 5 / 6) ≤
        R * ((2 / 3) * (1 + γ) + (5 / 6) * γ ^ 2)) :
    1 / 4 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (2 / 3 : ℝ)) (c := (5 / 6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_two_thirds_five_sixths] at h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessTwoThirds

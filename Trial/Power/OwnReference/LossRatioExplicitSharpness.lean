import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# An explicit tightness witness for the exact uniform loss-ratio bound

For `S = 1/2` and `c = 7/8`, the loss-ratio peak is at `γ = 1` and the
sharp constant is `1/3`.  The square-remainder identity below also shows that
this is the unique equality point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpness

open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The positive stationary point for `S = 1/2`, `c = 7/8` is exactly one. -/
theorem lossPeakGamma_one_half_seven_eighths :
    lossPeakGamma (1 / 2) (7 / 8) = 1 := by
  have hsqrt : Real.sqrt (25 / 256 : ℝ) = 5 / 16 := by
    rw [show (25 / 256 : ℝ) = (5 / 16) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for `S = 1/2`, `c = 7/8` is `1/3`. -/
theorem optimalLossRatio_one_half_seven_eighths :
    optimalLossRatio (1 / 2) (7 / 8) = 1 / 3 := by
  rw [optimalLossRatio, lossPeakGamma_one_half_seven_eighths]
  norm_num

/-- The combined uniform loss ratio agrees with this explicit value. -/
theorem uniformLossRatio_one_half_seven_eighths :
    uniformLossRatio (1 / 2) (7 / 8) = 1 / 3 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (1 / 2 : ℝ) < 7 / 8),
    optimalLossRatio_one_half_seven_eighths]

/-- At `γ = 1`, the quadratic loss ratio attains the value `1/3`. -/
theorem quadraticLossRatio_one_half_seven_eighths_one :
    quadraticLossRatio (1 / 2) (7 / 8) 1 = 1 / 3 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this instance.  In particular, the defect
vanishes precisely at the peak `γ = 1`. -/
theorem optimalLossRatio_sub_gap_one_half_seven_eighths (γ : ℝ) :
    (1 / 3) * ((1 / 2) * (1 + γ) + (7 / 8) * γ ^ 2) -
        (γ * (1 - 1 / 2) + γ ^ 2 * (1 - 7 / 8)) =
      (1 / 6) * (γ - 1) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_one_third_one_half_seven_eighths (γ : ℝ) :
    γ * (1 - 1 / 2) + γ ^ 2 * (1 - 7 / 8) ≤
      (1 / 3) * ((1 / 2) * (1 + γ) + (7 / 8) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_half_seven_eighths γ
  nlinarith [sq_nonneg (γ - 1)]

/-- Equality in the explicit bound holds exactly at `γ = 1`. -/
theorem loss_gap_eq_one_third_iff_one_half_seven_eighths {γ : ℝ} :
    γ * (1 - 1 / 2) + γ ^ 2 * (1 - 7 / 8) =
        (1 / 3) * ((1 / 2) * (1 + γ) + (7 / 8) * γ ^ 2) ↔ γ = 1 := by
  have h := optimalLossRatio_sub_gap_one_half_seven_eighths γ
  constructor
  · intro heq
    have hsquare : (γ - 1) ^ 2 = 0 := by linarith
    have hzero : γ - 1 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- No constant below `1/3` bounds this quadratic loss gap uniformly. -/
theorem one_third_le_of_forall_loss_gap_bound_one_half_seven_eighths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 1 / 2) + γ ^ 2 * (1 - 7 / 8) ≤
        R * ((1 / 2) * (1 + γ) + (7 / 8) * γ ^ 2)) :
    1 / 3 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (1 / 2 : ℝ)) (c := (7 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_one_half_seven_eighths] at h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpness

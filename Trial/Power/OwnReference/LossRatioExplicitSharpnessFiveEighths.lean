import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# A finite-attainment sharpness witness for the uniform loss ratio

At `S = 1/4` and `c = 5/8`, the quadratic loss ratio has its unique
maximum at `γ = 1`, where its value is one.  The square-remainder identity
proves both the bound and its equality case; evaluation at the peak shows
that no smaller uniform constant is possible.  This is a finite-attainment
companion to the asymptotic boundary witness in
`ExplicitBoundaryLossRatioSharpness.lean`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessFiveEighths

open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The positive stationary point for `S = 1/4`, `c = 5/8` is exactly one. -/
theorem lossPeakGamma_one_quarter_five_eighths :
    lossPeakGamma (1 / 4) (5 / 8) = 1 := by
  have hsqrt : Real.sqrt (81 / 1024 : ℝ) = 9 / 32 := by
    rw [show (81 / 1024 : ℝ) = (9 / 32) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for `S = 1/4`, `c = 5/8` is one. -/
theorem optimalLossRatio_one_quarter_five_eighths :
    optimalLossRatio (1 / 4) (5 / 8) = 1 := by
  rw [optimalLossRatio, lossPeakGamma_one_quarter_five_eighths]
  norm_num

/-- The combined uniform loss ratio agrees with this explicit value. -/
theorem uniformLossRatio_one_quarter_five_eighths :
    uniformLossRatio (1 / 4) (5 / 8) = 1 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (1 / 4 : ℝ) < 5 / 8),
    optimalLossRatio_one_quarter_five_eighths]

/-- At `γ = 1`, the quadratic loss ratio attains the value one. -/
theorem quadraticLossRatio_one_quarter_five_eighths_one :
    quadraticLossRatio (1 / 4) (5 / 8) 1 = 1 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this instance.  In particular, the defect
vanishes precisely at the peak `γ = 1`. -/
theorem optimalLossRatio_sub_gap_one_quarter_five_eighths (γ : ℝ) :
    (1 : ℝ) * ((1 / 4) * (1 + γ) + (5 / 8) * γ ^ 2) -
        (γ * (1 - 1 / 4) + γ ^ 2 * (1 - 5 / 8)) =
      (1 / 4) * (γ - 1) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_one_one_quarter_five_eighths (γ : ℝ) :
    γ * (1 - 1 / 4) + γ ^ 2 * (1 - 5 / 8) ≤
      (1 : ℝ) * ((1 / 4) * (1 + γ) + (5 / 8) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_quarter_five_eighths γ
  nlinarith [sq_nonneg (γ - 1)]

/-- Equality in the explicit bound holds exactly at `γ = 1`. -/
theorem loss_gap_eq_one_iff_one_quarter_five_eighths {γ : ℝ} :
    γ * (1 - 1 / 4) + γ ^ 2 * (1 - 5 / 8) =
        (1 : ℝ) * ((1 / 4) * (1 + γ) + (5 / 8) * γ ^ 2) ↔ γ = 1 := by
  have h := optimalLossRatio_sub_gap_one_quarter_five_eighths γ
  constructor
  · intro heq
    have hsquare : (γ - 1) ^ 2 = 0 := by nlinarith
    have hzero : γ - 1 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- Away from the peak the unit bound is strict. -/
theorem loss_gap_lt_one_of_ne_one_one_quarter_five_eighths {γ : ℝ}
    (hγ : γ ≠ 1) :
    γ * (1 - 1 / 4) + γ ^ 2 * (1 - 5 / 8) <
      (1 : ℝ) * ((1 / 4) * (1 + γ) + (5 / 8) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_quarter_five_eighths γ
  have hsquare : 0 < (γ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  nlinarith

/-- No constant below one bounds this quadratic loss gap uniformly. -/
theorem one_le_of_forall_loss_gap_bound_one_quarter_five_eighths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 1 / 4) + γ ^ 2 * (1 - 5 / 8) ≤
        R * ((1 / 4) * (1 + γ) + (5 / 8) * γ ^ 2)) :
    1 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (1 / 4 : ℝ)) (c := (5 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_one_quarter_five_eighths] at h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessFiveEighths

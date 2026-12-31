import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# A rational sharpness witness at `S = 2/5`, `c = 4/5`

The quadratic loss ratio has its unique maximum at `γ = 1`, where its
value is `1/2`.  The exact square remainder proves both the uniform bound
and its equality case; evaluation at the peak shows that no smaller
uniform constant is possible.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessTwoFifths

open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The positive stationary point for `S = 2/5`, `c = 4/5` is exactly one. -/
theorem lossPeakGamma_two_fifths_four_fifths :
    lossPeakGamma (2 / 5) (4 / 5) = 1 := by
  have hsqrt : Real.sqrt (64 / 625 : ℝ) = 8 / 25 := by
    rw [show (64 / 625 : ℝ) = (8 / 25) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for `S = 2/5`, `c = 4/5` is `1/2`. -/
theorem optimalLossRatio_two_fifths_four_fifths :
    optimalLossRatio (2 / 5) (4 / 5) = 1 / 2 := by
  rw [optimalLossRatio, lossPeakGamma_two_fifths_four_fifths]
  norm_num

/-- The combined uniform loss ratio agrees with this explicit value. -/
theorem uniformLossRatio_two_fifths_four_fifths :
    uniformLossRatio (2 / 5) (4 / 5) = 1 / 2 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (2 / 5 : ℝ) < 4 / 5),
    optimalLossRatio_two_fifths_four_fifths]

/-- At `γ = 1`, the quadratic loss ratio attains the value `1/2`. -/
theorem quadraticLossRatio_two_fifths_four_fifths_one :
    quadraticLossRatio (2 / 5) (4 / 5) 1 = 1 / 2 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this instance.  In particular, the defect
vanishes precisely at the peak `γ = 1`. -/
theorem optimalLossRatio_sub_gap_two_fifths_four_fifths (γ : ℝ) :
    (1 / 2 : ℝ) * ((2 / 5) * (1 + γ) + (4 / 5) * γ ^ 2) -
        (γ * (1 - 2 / 5) + γ ^ 2 * (1 - 4 / 5)) =
      (1 / 5 : ℝ) * (γ - 1) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_one_half_two_fifths_four_fifths (γ : ℝ) :
    γ * (1 - 2 / 5) + γ ^ 2 * (1 - 4 / 5) ≤
      (1 / 2 : ℝ) * ((2 / 5) * (1 + γ) + (4 / 5) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_two_fifths_four_fifths γ
  nlinarith [sq_nonneg (γ - 1)]

/-- Equality in the explicit bound holds exactly at `γ = 1`. -/
theorem loss_gap_eq_one_half_iff_two_fifths_four_fifths {γ : ℝ} :
    γ * (1 - 2 / 5) + γ ^ 2 * (1 - 4 / 5) =
        (1 / 2 : ℝ) * ((2 / 5) * (1 + γ) + (4 / 5) * γ ^ 2) ↔ γ = 1 := by
  have h := optimalLossRatio_sub_gap_two_fifths_four_fifths γ
  constructor
  · intro heq
    have hsquare : (γ - 1) ^ 2 = 0 := by nlinarith
    have hzero : γ - 1 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- Away from the peak the half bound is strict. -/
theorem loss_gap_lt_one_half_of_ne_one_two_fifths_four_fifths {γ : ℝ}
    (hγ : γ ≠ 1) :
    γ * (1 - 2 / 5) + γ ^ 2 * (1 - 4 / 5) <
      (1 / 2 : ℝ) * ((2 / 5) * (1 + γ) + (4 / 5) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_two_fifths_four_fifths γ
  have hsquare : 0 < (γ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  nlinarith

/-- No constant below `1/2` bounds this quadratic loss gap uniformly. -/
theorem one_half_le_of_forall_loss_gap_bound_two_fifths_four_fifths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 2 / 5) + γ ^ 2 * (1 - 4 / 5) ≤
        R * ((2 / 5) * (1 + γ) + (4 / 5) * γ ^ 2)) :
    1 / 2 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (2 / 5 : ℝ)) (c := (4 / 5 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_two_fifths_four_fifths] at h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessTwoFifths

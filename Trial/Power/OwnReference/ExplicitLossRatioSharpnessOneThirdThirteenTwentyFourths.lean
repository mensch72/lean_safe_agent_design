import Trial.Power.OwnReference.StockOwnUniformThreshold

/-!
# A rational sharpness witness at `S = 1/3`, `c = 13/24`

The quadratic loss ratio has its unique maximum at `γ = 2`, where its
value is one.  The exact square remainder proves the bound, its equality
case, and strictness away from the peak.  Evaluation at the peak shows
that no smaller uniform constant is possible.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths

open SafeAgents.StockChain.OwnFixedPoint.ExactThreshold
open SafeAgents.StockChain.OwnFixedPoint.FoldGammaRPeak

/-- The positive stationary point for `S = 1/3`, `c = 13/24` is exactly two. -/
theorem lossPeakGamma_one_third_thirteen_twentyfourths :
    lossPeakGamma (1 / 3) (13 / 24) = 2 := by
  have hsqrt : Real.sqrt (361 / 5184 : ℝ) = 19 / 72 := by
    rw [show (361 / 5184 : ℝ) = (19 / 72) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [lossPeakGamma] at *

/-- The exact optimal loss ratio for this instance is one. -/
theorem optimalLossRatio_one_third_thirteen_twentyfourths :
    optimalLossRatio (1 / 3) (13 / 24) = 1 := by
  rw [optimalLossRatio, lossPeakGamma_one_third_thirteen_twentyfourths]
  norm_num

/-- The combined uniform loss ratio agrees with this explicit value. -/
theorem uniformLossRatio_one_third_thirteen_twentyfourths :
    uniformLossRatio (1 / 3) (13 / 24) = 1 := by
  rw [uniformLossRatio_eq_optimalLossRatio_of_lt
    (by norm_num : (1 / 3 : ℝ) < 13 / 24),
    optimalLossRatio_one_third_thirteen_twentyfourths]

/-- At `γ = 2`, the quadratic loss ratio attains the value one. -/
theorem quadraticLossRatio_one_third_thirteen_twentyfourths_two :
    quadraticLossRatio (1 / 3) (13 / 24) 2 = 1 := by
  norm_num [quadraticLossRatio]

/-- The exact square remainder for this instance. -/
theorem optimalLossRatio_sub_gap_one_third_thirteen_twentyfourths (γ : ℝ) :
    (1 : ℝ) * ((1 / 3) * (1 + γ) + (13 / 24) * γ ^ 2) -
        (γ * (1 - 1 / 3) + γ ^ 2 * (1 - 13 / 24)) =
      (1 / 12 : ℝ) * (γ - 2) ^ 2 := by
  ring

/-- The explicit bound follows from the square remainder for every real `γ`. -/
theorem loss_gap_le_one_one_third_thirteen_twentyfourths (γ : ℝ) :
    γ * (1 - 1 / 3) + γ ^ 2 * (1 - 13 / 24) ≤
      (1 : ℝ) * ((1 / 3) * (1 + γ) + (13 / 24) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_third_thirteen_twentyfourths γ
  nlinarith [sq_nonneg (γ - 2)]

/-- Equality in the explicit bound holds exactly at `γ = 2`. -/
theorem loss_gap_eq_one_iff_one_third_thirteen_twentyfourths {γ : ℝ} :
    γ * (1 - 1 / 3) + γ ^ 2 * (1 - 13 / 24) =
        (1 : ℝ) * ((1 / 3) * (1 + γ) + (13 / 24) * γ ^ 2) ↔ γ = 2 := by
  have h := optimalLossRatio_sub_gap_one_third_thirteen_twentyfourths γ
  constructor
  · intro heq
    have hsquare : (γ - 2) ^ 2 = 0 := by nlinarith
    have hzero : γ - 2 = 0 := sq_eq_zero_iff.mp hsquare
    linarith
  · rintro rfl
    norm_num

/-- Away from the peak the unit bound is strict. -/
theorem loss_gap_lt_one_of_ne_two_one_third_thirteen_twentyfourths {γ : ℝ}
    (hγ : γ ≠ 2) :
    γ * (1 - 1 / 3) + γ ^ 2 * (1 - 13 / 24) <
      (1 : ℝ) * ((1 / 3) * (1 + γ) + (13 / 24) * γ ^ 2) := by
  have h := optimalLossRatio_sub_gap_one_third_thirteen_twentyfourths γ
  have hsquare : 0 < (γ - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  nlinarith

/-- On nonnegative discounts, the quadratic loss ratio is at most one. -/
theorem quadraticLossRatio_le_one_one_third_thirteen_twentyfourths {γ : ℝ}
    (hγ : 0 ≤ γ) :
    quadraticLossRatio (1 / 3) (13 / 24) γ ≤ 1 := by
  have hD : 0 < (1 / 3 : ℝ) * (1 + γ) + (13 / 24 : ℝ) * γ ^ 2 := by
    positivity
  rw [quadraticLossRatio, div_le_iff₀ hD]
  simpa using loss_gap_le_one_one_third_thirteen_twentyfourths γ

/-- On nonnegative discounts, equality of the quadratic loss ratio with one
characterises the peak. -/
theorem quadraticLossRatio_eq_one_iff_one_third_thirteen_twentyfourths {γ : ℝ}
    (hγ : 0 ≤ γ) :
    quadraticLossRatio (1 / 3) (13 / 24) γ = 1 ↔ γ = 2 := by
  have hD : 0 < (1 / 3 : ℝ) * (1 + γ) + (13 / 24 : ℝ) * γ ^ 2 := by
    positivity
  constructor
  · intro h
    rw [quadraticLossRatio] at h
    have h' := (div_eq_iff hD.ne').mp h
    apply (loss_gap_eq_one_iff_one_third_thirteen_twentyfourths).mp
    simpa using h'
  · rintro rfl
    exact quadraticLossRatio_one_third_thirteen_twentyfourths_two

/-- Away from the peak, the nonnegative quadratic loss ratio is strictly
below one. -/
theorem quadraticLossRatio_lt_one_of_ne_two_one_third_thirteen_twentyfourths {γ : ℝ}
    (hγ : 0 ≤ γ) (hne : γ ≠ 2) :
    quadraticLossRatio (1 / 3) (13 / 24) γ < 1 := by
  have hD : 0 < (1 / 3 : ℝ) * (1 + γ) + (13 / 24 : ℝ) * γ ^ 2 := by
    positivity
  rw [quadraticLossRatio, div_lt_iff₀ hD]
  simpa using loss_gap_lt_one_of_ne_two_one_third_thirteen_twentyfourths hne

/-- No constant below one bounds this quadratic loss gap uniformly. -/
theorem one_le_of_forall_loss_gap_bound_one_third_thirteen_twentyfourths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ →
      γ * (1 - 1 / 3) + γ ^ 2 * (1 - 13 / 24) ≤
        R * ((1 / 3) * (1 + γ) + (13 / 24) * γ ^ 2)) :
    1 ≤ R := by
  have h' := optimalLossRatio_le_of_forall
    (S := (1 / 3 : ℝ)) (c := (13 / 24 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  rwa [optimalLossRatio_one_third_thirteen_twentyfourths] at h'

/-- No constant below one bounds the quadratic loss ratio itself uniformly. -/
theorem one_le_of_forall_quadraticLossRatio_bound_one_third_thirteen_twentyfourths {R : ℝ}
    (h : ∀ γ : ℝ, 0 ≤ γ → quadraticLossRatio (1 / 3) (13 / 24) γ ≤ R) :
    1 ≤ R := by
  have h' := h 2 (by norm_num)
  rwa [quadraticLossRatio_one_third_thirteen_twentyfourths_two] at h'

end SafeAgents.StockChain.OwnFixedPoint.ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths

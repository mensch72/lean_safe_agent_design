import Trial.Power.Axioms.TwoRatesContinuousLeastLoss
import Trial.Power.Axioms.TwoRatesContinuousLeastLossAux
import Trial.Power.Axioms.TwoRatesContinuousStatics

/-!
# Explicit-plan facts for the continuous least-loss comparison

This module packages the explicit plan's conservation and loss formulas, and
proves the marginal--price product identity on its active tail.  It is kept
separate from the competitor comparison so that the analytic facts can be
reused independently.
-/

namespace SafeAgents.TwoRates.ContinuousLeastLossFinal.ExplicitPlan

open Set MeasureTheory
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality

/-- The explicit stock-use rate is an admissible plan. -/
theorem explicit_isPlan_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IsPlan (use A ωr θ) :=
  SafeAgents.TwoRates.ContinuousLeastLoss.isPlan_use hA hωr hθ

/-- The explicit stock-use rate has the prescribed total integral. -/
theorem explicit_integral_use_eq_totalUseIntegral {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ s in Ioi 0, use A ωr θ s) = totalUseIntegral A ωr θ :=
  SafeAgents.TwoRates.ContinuousLeastLoss.integral_use_eq_totalUseIntegral hA hωr hθ

/-- The explicit plan's analytic value is its normalized capability count. -/
theorem explicit_value_use_eq_count {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    value A (use A ωr θ) t = count A ωr θ t :=
  SafeAgents.TwoRates.ContinuousLeastLoss.value_use_eq_count hA hωr hθ t

/-- The explicit plan has strictly positive value at every date. -/
theorem explicit_value_use_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    0 < value A (use A ωr θ) t :=
  SafeAgents.TwoRates.ContinuousLeastLoss.value_use_pos hA hωr hθ t

/-- The explicit plan's loss integrand is integrable on the positive half-line. -/
theorem explicit_integrableOn_lossIntegrand_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (lossIntegrand A ωr θ (use A ωr θ)) (Ioi 0) volume :=
  SafeAgents.TwoRates.ContinuousLeastLoss.integrableOn_lossIntegrand_use hA hωr hθ

/-- Closed form for the explicit plan's loss. -/
theorem explicit_loss_use_eq {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + 1 / tailRate ωr θ) :=
  SafeAgents.TwoRates.ContinuousLeastLoss.loss_use_eq hA hωr hθ

/-- Closed form for the explicit plan's loss in the original rates. -/
theorem explicit_loss_use_eq_original_rates {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + (1 + θ) / ωr) :=
  SafeAgents.TwoRates.ContinuousLeastLoss.loss_use_eq_original_rates hA hωr hθ

/-- The explicit plan's loss is discounted total use divided by `A`. -/
theorem explicit_loss_use_eq_totalUseIntegral_div {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * totalUseIntegral A ωr θ / A :=
  SafeAgents.TwoRates.ContinuousLeastLoss.loss_use_eq_totalUseIntegral_div hA hωr hθ

/-- The same closed form in the quadrature `planLoss` spelling. -/
theorem explicit_planLoss_use_eq {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    planLoss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + 1 / tailRate ωr θ) :=
  explicit_loss_use_eq hA hωr hθ

/-- The explicit plan's analytic loss integrand is its count-loss integrand. -/
theorem explicit_lossIntegrand_use_eq_countLossIntegrand {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    lossIntegrand A ωr θ (use A ωr θ) t = countLossIntegrand A ωr θ t :=
  SafeAgents.TwoRates.ContinuousLeastLoss.lossIntegrand_use_eq_countLossIntegrand
    hA hωr hθ t

/-- The normalized total-use constant is strictly positive. -/
theorem explicit_totalUseIntegral_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < totalUseIntegral A ωr θ := by
  rw [totalUseIntegral_eq_one_add hωr hθ]
  positivity

/-- The explicit plan has strictly positive loss. -/
theorem explicit_loss_use_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < loss A ωr θ (use A ωr θ) := by
  rw [explicit_loss_use_eq hA hωr hθ]
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  positivity

/-- The explicit plan has strictly positive loss in the `planLoss` spelling. -/
theorem explicit_planLoss_use_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < planLoss A ωr θ (use A ωr θ) :=
  explicit_loss_use_pos hA hωr hθ

/-- The explicit plan's marginal price is positive. -/
theorem explicit_price_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    0 < price A ωr θ :=
  SafeAgents.TwoRates.ContinuousStock.price_pos hA hωr hθ

/-- Stock use times marginal value is price times stock use.  Before the ban
both sides vanish; from the ban onward the marginal value equals the price. -/
theorem use_mul_marginal_eq_price_mul_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    use A ωr θ t * marginal A ωr θ t = price A ωr θ * use A ωr θ t := by
  by_cases ht : t < ban A ωr θ
  · rw [use_eq_zero_of_lt_ban ht]
    simp
  · have ht' : ban A ωr θ ≤ t := le_of_not_gt ht
    rw [marginal_eq_price_after hA hωr hθ ht']
    ring

/-- The same product identity with the price factor on the right. -/
theorem use_mul_marginal_eq_use_mul_price {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    use A ωr θ t * marginal A ωr θ t = use A ωr θ t * price A ωr θ := by
  rw [use_mul_marginal_eq_price_mul_use hA hωr hθ t]
  ring

/-- The explicit plan's use--marginal product is integrable on `Ioi 0`. -/
theorem integrableOn_use_mul_marginal {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (fun t => use A ωr θ t * marginal A ωr θ t) (Ioi 0) volume := by
  have h := (SafeAgents.TwoRates.ContinuousLeastLoss.integrableOn_use hA hωr hθ).const_mul
    (price A ωr θ)
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  exact (use_mul_marginal_eq_price_mul_use hA hωr hθ t).symm

/-- The explicit plan's use--marginal integral is price times total use. -/
theorem integral_use_mul_marginal_eq {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    (∫ t in Ioi 0, use A ωr θ t * marginal A ωr θ t) =
      price A ωr θ * totalUseIntegral A ωr θ := by
  calc
    (∫ t in Ioi 0, use A ωr θ t * marginal A ωr θ t) =
        ∫ t in Ioi 0, price A ωr θ * use A ωr θ t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      exact use_mul_marginal_eq_price_mul_use hA hωr hθ t
    _ = price A ωr θ * ∫ t in Ioi 0, use A ωr θ t := by
      rw [MeasureTheory.integral_const_mul]
    _ = price A ωr θ * totalUseIntegral A ωr θ := by
      rw [explicit_integral_use_eq_totalUseIntegral hA hωr hθ]

end SafeAgents.TwoRates.ContinuousLeastLossFinal.ExplicitPlan

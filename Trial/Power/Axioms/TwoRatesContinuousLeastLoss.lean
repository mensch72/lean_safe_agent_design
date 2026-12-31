import Trial.Power.Axioms.TwoRatesContinuousOptimality
import Trial.Power.Axioms.TwoRatesContinuousOptimalityAnalytic
import Trial.Power.Axioms.TwoRatesContinuousCertificate

/-!
# Statement and API compatibility for continuous-stock least loss

The analytic and quadrature modules use definitionally equal but differently named
value and loss functions.  This file records those bridges and states the requested
least-loss claim in both spellings.  The `...Claim` definitions are specifications,
not proofs of optimality.
-/

namespace SafeAgents.TwoRates.ContinuousLeastLoss

open Set MeasureTheory
open SafeAgents.TwoRates.ContinuousStock
open SafeAgents.TwoRates.ContinuousOptimality

/-- The analytic and quadrature tail values are definitionally equal. -/
theorem value_eq_planValue (A : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    value A n t = planValue A n t := rfl

/-- The quadrature and analytic tail values are definitionally equal. -/
theorem planValue_eq_value (A : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    planValue A n t = value A n t := rfl

/-- The analytic loss integrand written with the quadrature tail value. -/
theorem lossIntegrand_eq_planValue (A ωr θ : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    lossIntegrand A ωr θ n t =
      Real.exp (-ωr * t) * (planValue A n t) ^ (-θ) := rfl

/-- The analytic and quadrature losses are definitionally equal. -/
theorem loss_eq_planLoss (A ωr θ : ℝ) (n : ℝ → ℝ) :
    loss A ωr θ n = planLoss A ωr θ n := rfl

/-- The quadrature and analytic losses are definitionally equal. -/
theorem planLoss_eq_loss (A ωr θ : ℝ) (n : ℝ → ℝ) :
    planLoss A ωr θ n = loss A ωr θ n := rfl

/-- The explicit plan's analytic value is its normalized capability count. -/
theorem value_use_eq_count {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    value A (use A ωr θ) t = count A ωr θ t := by
  rw [value_eq_planValue]
  exact planValue_use hA hωr hθ t

/-- The explicit plan has strictly positive analytic value at every date. -/
theorem value_use_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    0 < value A (use A ωr θ) t := by
  rw [value_use_eq_count hA hωr hθ]
  exact count_pos A ωr θ t

/-- The explicit plan's analytic loss integrand is its count-loss integrand. -/
theorem lossIntegrand_use_eq_countLossIntegrand {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (t : ℝ) :
    lossIntegrand A ωr θ (use A ωr θ) t = countLossIntegrand A ωr θ t := by
  unfold lossIntegrand countLossIntegrand
  rw [value_use_eq_count hA hωr hθ]

/-- The explicit plan's analytic loss integrand is integrable on `Ioi 0`. -/
theorem integrableOn_lossIntegrand_use {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    IntegrableOn (lossIntegrand A ωr θ (use A ωr θ)) (Ioi 0) volume := by
  change IntegrableOn
    (fun t => Real.exp (-ωr * t) * (value A (use A ωr θ) t) ^ (-θ))
    (Ioi 0) volume
  simpa only [value_eq_planValue] using
    (integrableOn_planLossIntegrand_use hA hωr hθ)

/-- Closed form for the explicit plan's analytic loss. -/
theorem loss_use_eq {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + 1 / tailRate ωr θ) := by
  rw [loss_eq_planLoss]
  exact planLoss_use_eq hA hωr hθ

/-- Closed form for the explicit plan's analytic loss in the original rates. -/
theorem loss_use_eq_original_rates {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * (1 / A + (1 + θ) / ωr) := by
  rw [loss_eq_planLoss]
  exact planLoss_use_eq_original_rates hA hωr hθ

/-- The explicit plan's analytic loss is discounted total use divided by `A`. -/
theorem loss_use_eq_totalUseIntegral_div {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    loss A ωr θ (use A ωr θ) =
      Real.exp (-ωr * ban A ωr θ) * totalUseIntegral A ωr θ / A := by
  rw [loss_eq_planLoss]
  exact planLoss_use_eq_totalUseIntegral_div hA hωr hθ

/-- The requested least-loss proposition in the quadrature spelling, with every
hypothesis explicit.  This is a specification of the goal, not an optimality proof. -/
def PlanLossLeastLossClaim (A ωr θ : ℝ) (n' : ℝ → ℝ) : Prop :=
  0 < A → 0 < ωr → 0 < θ → IsPlan n' →
    (∫ s in Ioi (0 : ℝ), n' s) ≤ totalUseIntegral A ωr θ →
    (∀ t ∈ Ioi (0 : ℝ), 0 < planValue A n' t) →
    (IntegrableOn
      (fun t => Real.exp (-ωr * t) * (planValue A n' t) ^ (-θ))
      (Ioi 0) volume) →
    planLoss A ωr θ (use A ωr θ) ≤ planLoss A ωr θ n'

/-- The requested least-loss proposition in the analytic spelling, with every
hypothesis explicit.  This is a specification of the goal, not an optimality proof. -/
def AnalyticLeastLossClaim (A ωr θ : ℝ) (n' : ℝ → ℝ) : Prop :=
  0 < A → 0 < ωr → 0 < θ → IsPlan n' →
    (∫ s in Ioi (0 : ℝ), n' s) ≤ totalUseIntegral A ωr θ →
    (∀ t ∈ Ioi (0 : ℝ), 0 < value A n' t) →
    (IntegrableOn (lossIntegrand A ωr θ n') (Ioi 0) volume) →
    loss A ωr θ (use A ωr θ) ≤ loss A ωr θ n'

/-- The quadrature and analytic specifications are definitionally equivalent. -/
theorem planLossLeastLossClaim_iff_analyticLeastLossClaim
    (A ωr θ : ℝ) (n' : ℝ → ℝ) :
    PlanLossLeastLossClaim A ωr θ n' ↔ AnalyticLeastLossClaim A ωr θ n' := by
  rfl

end SafeAgents.TwoRates.ContinuousLeastLoss

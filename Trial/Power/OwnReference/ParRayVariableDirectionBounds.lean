import Trial.Power.OwnReference.ParScoreSpaceRegularity
import Trial.Power.OwnReference.ParRaySecondOrderRates

/-!
# Variable-direction Lipschitz bounds on two-action Par rays

The residual score is independent of the ray direction.  Consequently, when
two directions are compared at the same ray parameter and reference, only the
assistance and continuation-power slopes contribute to the change in the
sigmoid argument.  This file makes that cancellation and the resulting
quarter-Lipschitz estimate explicit.
-/

namespace SafeAgents.Constrained.ParRayVariableDirectionBounds

open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParScoreSpaceRegularity

variable {A : Type}

/-- The difference of two affine ray gaps is independent of the residual
score and is linear in the two direction displacements. -/
theorem parRayAffineGap_sub_direction (P : Par) (c : ChoicePoint A)
    (r u₁ v₁ u₂ v₂ : ℝ) (a b : A) (t : ℝ) :
    parRayAffineGap P c r u₁ v₁ a b t -
        parRayAffineGap P c r u₂ v₂ a b t =
      t * ((u₁ - u₂) * (P.weight r * (c.assist a - c.assist b)) +
        (v₁ - v₂) * ((1 - P.weight r) * (c.after a - c.after b))) := by
  simp only [parRayAffineGap, parRaySlope, parRayResidual]
  ring

/-- Two-action laws on rays with different directions satisfy the global
quarter-Lipschitz estimate in their affine score gaps. -/
theorem abs_law_withStrengths_ray_two_sub_le_quarter_affineGap
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u₁ v₁ u₂ v₂ t : ℝ) :
    |(P.withStrengths (u₁ * t) (v₁ * t)).law c r a -
        (P.withStrengths (u₂ * t) (v₂ * t)).law c r a| ≤
      (1 / 4 : ℝ) * |parRayAffineGap P c r u₁ v₁ a b t -
        parRayAffineGap P c r u₂ v₂ a b t| := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm,
    law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  have h := SafeAgents.StockChain.OwnFixedPoint.Contraction.abs_stockLogistic_sub_le_quarter
    (parRayAffineGap P c r u₁ v₁ a b t)
    (parRayAffineGap P c r u₂ v₂ a b t)
  simpa only [SafeAgents.StockChain.OwnFixedPoint.Contraction.stockLogistic_eq_sigmoid,
    parRayAffineGap] using h

/-- Explicit variable-direction quarter-Lipschitz bound for a two-action Par
ray.  The fixed residual score cancels, leaving only the two direction
 displacements and their assistance/continuation-power coefficients. -/
theorem abs_law_withStrengths_ray_two_sub_le_quarter_direction
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u₁ v₁ u₂ v₂ t : ℝ) :
    |(P.withStrengths (u₁ * t) (v₁ * t)).law c r a -
        (P.withStrengths (u₂ * t) (v₂ * t)).law c r a| ≤
      (1 / 4 : ℝ) * |t * ((u₁ - u₂) *
          (P.weight r * (c.assist a - c.assist b)) +
        (v₁ - v₂) * ((1 - P.weight r) * (c.after a - c.after b)))| := by
  rw [← parRayAffineGap_sub_direction P c r u₁ v₁ u₂ v₂ a b t]
  exact abs_law_withStrengths_ray_two_sub_le_quarter_affineGap
    P hbeta hab hm r u₁ v₁ u₂ v₂ t

end SafeAgents.Constrained.ParRayVariableDirectionBounds

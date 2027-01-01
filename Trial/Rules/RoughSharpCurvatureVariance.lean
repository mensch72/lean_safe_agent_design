import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# Centered variance as a raw second moment

The algebraic identity is kept separate from the logarithmic results so that it
can be used with any integrand in a Jensen inequality.
-/

namespace SafeAgents.SharpCurvature

open MeasureTheory Set
open SafeAgents

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For an integrable identity and raw second moment, centered variance is the
raw second moment minus the squared mean. -/
theorem variance_eq_integral_sq_sub_sq_mean
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    SharpMeasureVariance.variance μ =
      (∫ x, x ^ 2 ∂μ) - (SharpMeasureVariance.mean μ) ^ 2 := by
  let A := SharpMeasureVariance.mean μ
  have hlin : Integrable (fun x : ℝ => 2 * A * x) μ := hid.const_mul (2 * A)
  have hconst : Integrable (fun _ : ℝ => A ^ 2) μ := integrable_const _
  have heq : (fun x : ℝ => (x - A) ^ 2) =
      (fun x => x ^ 2 - 2 * A * x + A ^ 2) := by
    funext x
    ring
  change (∫ x, (x - A) ^ 2 ∂μ) = (∫ x, x ^ 2 ∂μ) - A ^ 2
  have hsub : Integrable (fun x : ℝ => x ^ 2 - 2 * A * x) μ := hsq.sub hlin
  rw [heq, integral_add hsub hconst, integral_sub hsq hlin,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  dsimp [A, SharpMeasureVariance.mean]
  ring

/-- Integrability of the identity and raw second moment implies integrability
of the centered square used in the definition of variance. -/
theorem integrable_sq_sub_mean_of_integrable
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun x : ℝ => (x - SharpMeasureVariance.mean μ) ^ 2) μ := by
  have heq : (fun x : ℝ => (x - SharpMeasureVariance.mean μ) ^ 2) =
      (fun x => x ^ 2 - (2 * SharpMeasureVariance.mean μ) * x +
        (SharpMeasureVariance.mean μ) ^ 2) := by
    funext x
    ring
  rw [heq]
  exact (hsq.sub (hid.const_mul (2 * SharpMeasureVariance.mean μ))).add
    (integrable_const (μ := μ) ((SharpMeasureVariance.mean μ) ^ 2))

end SafeAgents.SharpCurvature

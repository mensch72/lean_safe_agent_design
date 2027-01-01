import Trial.Rules.RoughSharpJensenAdapter
import Trial.Rules.RoughSharpJensenVariance

/-!
# Variance bounds through the finite-law measure bridge

For a finitely supported law pushed forward to `ℝ`, the Bochner mean, centered
second moment, logarithmic gap, and additive-level gap are definitionally the
corresponding finite expectations after applying the bridge integral formula.
These theorems record that compatibility in both directions; they do not assume
any general arbitrary-measure variance theorem.
-/

namespace SafeAgents.SharpMeasureVarianceBridge

open MeasureTheory
open SafeAgents

/-- The centered second moment of a finite pushforward is the finite-law variance. -/
theorem integral_variance_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) :
    (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
      ∂SharpMeasureBridge.finitePushforward law X) =
        SharpStability.variance law X := by
  rw [SharpMeasureBridge.integral_id_finitePushforward hlaw X,
    SharpMeasureBridge.integral_finitePushforward hlaw X]
  rfl

/-- The Bochner logarithmic Jensen gap of a finite pushforward is `logGap`. -/
theorem integral_log_gap_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) :
    Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X =
      SharpStability.logGap law X := by
  rw [SharpMeasureBridge.integral_id_finitePushforward hlaw X,
    SharpMeasureBridge.integral_log_finitePushforward hlaw X]
  rfl

/-- The Bochner additive-level gap of a finite pushforward is `levelGap`. -/
theorem integral_level_gap_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) (ζ : ℝ) :
    levelI ζ (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, levelI ζ x ∂SharpMeasureBridge.finitePushforward law X =
      SharpStability.levelGap ζ law X := by
  rw [SharpMeasureBridge.integral_id_finitePushforward hlaw X,
    SharpMeasureBridge.integral_finitePushforward hlaw X (levelI ζ)]
  rfl

/-- The arbitrary-measure and finite-law forms of the logarithmic variance
bounds are equivalent for a finite pushforward. -/
theorem integral_log_gap_variance_bounds_finitePushforward_iff {Ω : Type}
    {law : Meas ℝ Ω} (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ} :
    ((∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ∧
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ≤
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * m ^ 2)) ↔
    (SharpStability.variance law X / (2 * M ^ 2) ≤ SharpStability.logGap law X ∧
      SharpStability.logGap law X ≤ SharpStability.variance law X / (2 * m ^ 2)) := by
  rw [integral_variance_finitePushforward hlaw.1 X,
    integral_log_gap_finitePushforward hlaw.1 X]

/-- The finite variance theorem gives the same bounds for its Mathlib pushforward. -/
theorem integral_log_gap_variance_bounds_finitePushforward {Ω : Type}
    {law : Meas ℝ Ω} {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ∧
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ≤
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * m ^ 2) :=
  (integral_log_gap_variance_bounds_finitePushforward_iff hlaw X).2
    (SharpVariance.expect_log_gap_variance_bounds hlaw hm hM hX)

/-- Conversely, any proof of the integral bounds on a finite pushforward
specializes to the original finite-law bounds. -/
theorem expect_log_gap_variance_bounds_of_integral_finitePushforward {Ω : Type}
    {law : Meas ℝ Ω} (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (h : (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ∧
      Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ≤
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) / (2 * m ^ 2)) :
    SharpStability.variance law X / (2 * M ^ 2) ≤ SharpStability.logGap law X ∧
      SharpStability.logGap law X ≤ SharpStability.variance law X / (2 * m ^ 2) :=
  (integral_log_gap_variance_bounds_finitePushforward_iff hlaw X).1 h

/-- Centered second moments of finite pushforwards are nonnegative. -/
theorem integral_variance_nonneg_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) :
    0 ≤ ∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
      ∂SharpMeasureBridge.finitePushforward law X := by
  rw [integral_variance_finitePushforward hlaw X]
  exact SharpVariance.variance_nonneg hlaw X

/-- Positive integral variance gives a strictly positive gap on a finite pushforward. -/
theorem integral_log_gap_pos_of_variance_pos_finitePushforward {Ω : Type}
    {law : Meas ℝ Ω} {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M)
    (hv : 0 < ∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
      ∂SharpMeasureBridge.finitePushforward law X) :
    0 < Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
      ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X := by
  rw [integral_variance_finitePushforward hlaw.1 X] at hv
  rw [integral_log_gap_finitePushforward hlaw.1 X]
  exact SharpVariance.expect_log_gap_pos_of_variance_pos hlaw hm hM hX hv

/-- Zero gap and zero variance coincide on a finite pushforward. -/
theorem integral_log_gap_eq_zero_iff_variance_eq_zero_finitePushforward {Ω : Type}
    {law : Meas ℝ Ω} {X : Ω → ℝ} {m M : ℝ} (hlaw : Meas.IsProb law)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    (Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X = 0) ↔
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) = 0 := by
  rw [integral_variance_finitePushforward hlaw.1 X,
    integral_log_gap_finitePushforward hlaw.1 X]
  exact SharpVariance.expect_log_gap_eq_zero_iff_variance_eq_zero hlaw hm hM hX

/-- Every centered squared deviation is integrable on a finite pushforward. -/
theorem integrable_sq_sub_mean_finitePushforward {Ω : Type} (law : Meas ℝ Ω)
    (X : Ω → ℝ) :
    Integrable
      (fun x => (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2)
      (SharpMeasureBridge.finitePushforward law X) :=
  SharpMeasureFiniteAdapter.integrable_finitePushforward law X _

/-- The finite-pushforward interface extended by integrability of the variance
integrand, so it can be fed directly to an arbitrary-measure variance theorem. -/
theorem finitePushforward_variance_interface {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) ∧
      (∀ᵐ x ∂SharpMeasureBridge.finitePushforward law X, m ≤ x ∧ x ≤ M) ∧
      Integrable id (SharpMeasureBridge.finitePushforward law X) ∧
      Integrable Real.log (SharpMeasureBridge.finitePushforward law X) ∧
      Integrable
        (fun x => (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2)
        (SharpMeasureBridge.finitePushforward law X) := by
  exact ⟨SharpMeasureBridge.isProbabilityMeasure_finitePushforward hlaw X,
    SharpMeasureBridge.ae_finitePushforward_of_support_bounds hX,
    SharpMeasureFiniteAdapter.integrable_id_finitePushforward law X,
    SharpMeasureFiniteAdapter.integrable_log_finitePushforward law X,
    integrable_sq_sub_mean_finitePushforward law X⟩

/-- Positive-`ζ` level bounds on a finite pushforward, obtained by rewriting
the integral variance and level gap to their finite-law counterparts. -/
theorem integral_levelI_variance_bounds_finitePushforward_of_pos {Ω : Type}
    {law : Meas ℝ Ω} {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law)
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) /
        (2 * M ^ 2 * ζ * Real.log 2) ≤
      levelI ζ (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, levelI ζ x ∂SharpMeasureBridge.finitePushforward law X ∧
      levelI ζ (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, levelI ζ x ∂SharpMeasureBridge.finitePushforward law X ≤
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) /
        (2 * m ^ 2 * ζ * Real.log 2) := by
  rw [integral_variance_finitePushforward hlaw.1 X,
    integral_level_gap_finitePushforward hlaw.1 X ζ]
  exact SharpVariance.expect_levelI_variance_bounds_of_pos hlaw hζ hm hM hX

/-- Negative-`ζ` level bounds on a finite pushforward; the negative scale
reverses the two logarithmic bounds. -/
theorem integral_levelI_variance_bounds_finitePushforward_of_neg {Ω : Type}
    {law : Meas ℝ Ω} {X : Ω → ℝ} {m M ζ : ℝ} (hlaw : Meas.IsProb law)
    (hζ : ζ < 0) (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) /
        (2 * m ^ 2 * ζ * Real.log 2) ≤
      levelI ζ (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, levelI ζ x ∂SharpMeasureBridge.finitePushforward law X ∧
      levelI ζ (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, levelI ζ x ∂SharpMeasureBridge.finitePushforward law X ≤
      (∫ x, (x - (∫ y, y ∂SharpMeasureBridge.finitePushforward law X)) ^ 2
        ∂SharpMeasureBridge.finitePushforward law X) /
        (2 * M ^ 2 * ζ * Real.log 2) := by
  rw [integral_variance_finitePushforward hlaw.1 X,
    integral_level_gap_finitePushforward hlaw.1 X ζ]
  exact SharpVariance.expect_levelI_variance_bounds_of_neg hlaw hζ hm hM hX

end SafeAgents.SharpMeasureVarianceBridge

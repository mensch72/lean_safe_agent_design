import Trial.Rules.RoughSharpJensenMeasure

/-!
# Finite-law adapters for arbitrary-measure Jensen theorems

The measure associated to a `SafeAgents.Meas` is a finite sum of Dirac masses.
Consequently every real-valued function on its (finite) support is Bochner
integrable, with no measurability assumption on the function.  This file packages
that fact with the probability, support, and integral formulas already proved in
`SafeAgents.SharpMeasureBridge`.
-/

namespace SafeAgents.SharpMeasureFiniteAdapter

open MeasureTheory
open SafeAgents

/-- Every real-valued function is integrable against the measure associated to a
finitely supported law.  Negative finite weights are truncated by `toMeasure`, so
nonnegativity of the law is not needed for this integrability statement. -/
theorem integrable_toMeasure {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] (law : Meas ℝ α) (f : α → ℝ) :
    Integrable f law.toMeasure := by
  rw [Meas.toMeasure_eq_sum]
  refine integrable_finsetSum_measure.2 ?_
  intro a _
  exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Every real-valued function is integrable against a finite law pushed forward
to `ℝ`. -/
theorem integrable_finitePushforward {Ω : Type} (law : Meas ℝ Ω) (X : Ω → ℝ)
    (f : ℝ → ℝ) : Integrable f (SharpMeasureBridge.finitePushforward law X) := by
  exact integrable_toMeasure (Meas.map X law) f

/-- The identity is integrable against the measure of a finite real law. -/
theorem integrable_id_toMeasure {law : Meas ℝ ℝ} : Integrable id law.toMeasure := by
  simpa only [id_eq] using integrable_toMeasure law id

/-- The natural logarithm is integrable against the measure of a finite real law. -/
theorem integrable_log_toMeasure {law : Meas ℝ ℝ} :
    Integrable Real.log law.toMeasure :=
  integrable_toMeasure law Real.log

/-- The identity is integrable against a finite law pushed forward to `ℝ`. -/
theorem integrable_id_finitePushforward {Ω : Type} (law : Meas ℝ Ω) (X : Ω → ℝ) :
    Integrable id (SharpMeasureBridge.finitePushforward law X) := by
  simpa only [id_eq] using integrable_finitePushforward law X id

/-- The natural logarithm is integrable against a finite law pushed forward to `ℝ`. -/
theorem integrable_log_finitePushforward {Ω : Type} (law : Meas ℝ Ω) (X : Ω → ℝ) :
    Integrable Real.log (SharpMeasureBridge.finitePushforward law X) :=
  integrable_finitePushforward law X Real.log

/-- The mean integral for a finite real law, specialized from the general
`Meas.integral_toMeasure` formula. -/
theorem integral_id_toMeasure {law : Meas ℝ ℝ} (hlaw : Meas.NonNeg law) :
    ∫ x, x ∂law.toMeasure = Meas.expect law (fun x => x) := by
  exact Meas.integral_toMeasure hlaw (fun x => x)

/-- The logarithmic integral for a finite real law, specialized from the general
`Meas.integral_toMeasure` formula. -/
theorem integral_log_toMeasure {law : Meas ℝ ℝ} (hlaw : Meas.NonNeg law) :
    ∫ x, Real.log x ∂law.toMeasure = Meas.expect law (fun x => Real.log x) :=
  Meas.integral_toMeasure hlaw Real.log

/-- All hypotheses of an arbitrary-probability-measure theorem on `ℝ` for the
measure associated to a finite real probability law. -/
theorem toMeasure_arbitraryMeasure_interface {law : Meas ℝ ℝ}
    (hlaw : Meas.IsProb law) {m M : ℝ}
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    IsProbabilityMeasure law.toMeasure ∧
      (∀ᵐ x ∂law.toMeasure, m ≤ x ∧ x ≤ M) ∧
      Integrable id law.toMeasure ∧ Integrable Real.log law.toMeasure := by
  refine ⟨Meas.isProbabilityMeasure_toMeasure hlaw,
    SharpMeasureBridge.ae_toMeasure_of_support_bounds hX,
    integrable_id_toMeasure, integrable_log_toMeasure⟩

/-- All hypotheses of an arbitrary-probability-measure theorem on `ℝ` for a finite
probability law pushed forward along `X`. -/
theorem finitePushforward_arbitraryMeasure_interface {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) ∧
      (∀ᵐ x ∂SharpMeasureBridge.finitePushforward law X, m ≤ x ∧ x ≤ M) ∧
      Integrable id (SharpMeasureBridge.finitePushforward law X) ∧
      Integrable Real.log (SharpMeasureBridge.finitePushforward law X) := by
  refine ⟨SharpMeasureBridge.isProbabilityMeasure_finitePushforward hlaw X,
    SharpMeasureBridge.ae_finitePushforward_of_support_bounds hX,
    integrable_id_finitePushforward law X, integrable_log_finitePushforward law X⟩

/-- The finite-real-law interface also has mass one on the closed interval. -/
theorem toMeasure_arbitraryMeasure_interface_Icc {law : Meas ℝ ℝ}
    (hlaw : Meas.IsProb law) {m M : ℝ}
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    IsProbabilityMeasure law.toMeasure ∧ law.toMeasure (Set.Icc m M) = 1 ∧
      Integrable id law.toMeasure ∧ Integrable Real.log law.toMeasure := by
  refine ⟨Meas.isProbabilityMeasure_toMeasure hlaw,
    SharpMeasureBridge.toMeasure_Icc_eq_one hlaw hX,
    integrable_id_toMeasure, integrable_log_toMeasure⟩

/-- The finite-pushforward interface also has mass one on the closed interval. -/
theorem finitePushforward_arbitraryMeasure_interface_Icc {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) ∧
      SharpMeasureBridge.finitePushforward law X (Set.Icc m M) = 1 ∧
      Integrable id (SharpMeasureBridge.finitePushforward law X) ∧
      Integrable Real.log (SharpMeasureBridge.finitePushforward law X) := by
  refine ⟨SharpMeasureBridge.isProbabilityMeasure_finitePushforward hlaw X,
    SharpMeasureBridge.finitePushforward_Icc_eq_one hlaw X hX,
    integrable_id_finitePushforward law X, integrable_log_finitePushforward law X⟩

end SafeAgents.SharpMeasureFiniteAdapter

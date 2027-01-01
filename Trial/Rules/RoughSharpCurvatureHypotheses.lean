import Trial.Rules.RoughSharpJensenMeasureVariance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Hypothesis closure for second-order Jensen gaps

These lemmas derive the measure-theoretic hypotheses from almost-everywhere
support in a compact interval.  In particular, global measurability of `f` is
not needed: continuity on the supporting interval suffices.
-/

namespace SafeAgents.SharpCurvature.Hypotheses

open MeasureTheory Set Function
open scoped ContDiff
open SafeAgents.SharpMeasureVariance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- A function continuous on a compact supporting interval is a.e. strongly
measurable for every measure supported there a.e.  No global measurability
assumption on the function is needed. -/
theorem aestronglyMeasurable_of_continuousOn_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : AEStronglyMeasurable f μ := by
  have h := hf.aestronglyMeasurable_of_isCompact (μ := μ)
    isCompact_Icc measurableSet_Icc
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- A function continuous on a compact supporting interval is integrable for
every probability measure supported there a.e. -/
theorem integrable_of_continuousOn_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable f μ := by
  have h := hf.integrableOn_of_subset_isCompact (μ := μ)
    isCompact_Icc measurableSet_Icc Subset.rfl (measure_ne_top μ (Icc a b))
  change Integrable f (μ.restrict (Icc a b)) at h
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The identity is integrable under compact a.e. support. -/
theorem integrable_id_of_ae_mem_Icc' {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable (fun x : ℝ => x) μ :=
  integrable_of_continuousOn_of_ae_mem_Icc continuousOn_id hμ

/-- The raw second moment is integrable under compact a.e. support. -/
theorem integrable_sq_of_ae_mem_Icc {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable (fun x : ℝ => x ^ 2) μ :=
  integrable_of_continuousOn_of_ae_mem_Icc (continuousOn_id.pow 2) hμ

/-- The mean belongs to the same compact interval as the a.e. support. -/
theorem mean_mem_Icc_of_ae_mem_Icc {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : mean μ ∈ Icc a b := by
  have hid : Integrable (fun x : ℝ => x) μ := integrable_id_of_ae_mem_Icc' hμ
  exact ⟨SafeAgents.SharpMeasure.lower_endpoint_le_integral_id hμ hid,
    SafeAgents.SharpMeasure.integral_id_le_upper_endpoint hμ hid⟩

/-- All first- and second-moment integrability hypotheses follow from compact
a.e. support.  The centered-square statement uses the existing sharp-variance
API, while the raw statements above also apply to arbitrary real endpoints. -/
theorem moment_integrability_of_ae_mem_Icc {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (fun x : ℝ => x) μ ∧ Integrable (fun x : ℝ => x ^ 2) μ ∧
      Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ ∧ mean μ ∈ Icc a b :=
  ⟨integrable_id_of_ae_mem_Icc' hμ, integrable_sq_of_ae_mem_Icc hμ,
    SafeAgents.SharpMeasureVariance.integrable_sq_sub_mean_of_ae_mem_Icc hμ,
    mean_mem_Icc_of_ae_mem_Icc hμ⟩

/-- A product of two functions continuous on the supporting interval is
integrable, with no global measurability assumptions. -/
theorem integrable_mul_of_continuousOn_of_ae_mem_Icc
    {a b : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (fun x => f x * g x) μ :=
  integrable_of_continuousOn_of_ae_mem_Icc (hf.mul hg) hμ

/-- Every iterated derivative within a nondegenerate compact interval, up to
the order of continuous differentiability, is integrable against a measure
supported in that interval a.e. -/
theorem integrable_iteratedDerivWithin_of_contDiffOn_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hmn : m ≤ n)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (iteratedDerivWithin m f (Icc a b)) μ :=
  integrable_of_continuousOn_of_ae_mem_Icc
    (hf.continuousOn_iteratedDerivWithin hmn (uniqueDiffOn_Icc hab)) hμ

/-- The first derivative within the interval is integrable for a `C¹` function. -/
theorem integrable_derivWithin_of_contDiffOn_one_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (derivWithin f (Icc a b)) μ := by
  simpa using
    (integrable_iteratedDerivWithin_of_contDiffOn_of_ae_mem_Icc
      (μ := μ) (m := 1) hab hf (by norm_num) hμ)

/-- The second iterated derivative within the interval is integrable for a
`C²` function. -/
theorem integrable_iteratedDerivWithin_two_of_contDiffOn_two_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (iteratedDerivWithin 2 f (Icc a b)) μ :=
  integrable_iteratedDerivWithin_of_contDiffOn_of_ae_mem_Icc
    (μ := μ) hab hf (by norm_num) hμ

/-- Continuous differentiability on the supporting interval implies
integrability of the function itself. -/
theorem integrable_of_contDiffOn_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable f μ :=
  integrable_of_continuousOn_of_ae_mem_Icc hf.continuousOn hμ

/-- Every global iterated derivative up to the order of a globally `Cⁿ`
function is integrable under compact a.e. support. -/
theorem integrable_iteratedDeriv_of_contDiff_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} {n : ℕ∞ω} {m : ℕ}
    (hf : ContDiff ℝ n f) (hmn : m ≤ n) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (iteratedDeriv m f) μ :=
  integrable_of_continuousOn_of_ae_mem_Icc
    (hf.continuous_iteratedDeriv m hmn).continuousOn hμ

/-- The global first derivative of a globally `C¹` function is integrable
under compact a.e. support. -/
theorem integrable_deriv_of_contDiff_one_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable (deriv f) μ := by
  simpa using
    (integrable_iteratedDeriv_of_contDiff_of_ae_mem_Icc
      (μ := μ) (m := 1) hf (by norm_num) hμ)

/-- The global second derivative of a globally `C²` function is integrable
under compact a.e. support. -/
theorem integrable_deriv_deriv_of_contDiff_two_of_ae_mem_Icc
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) : Integrable (deriv (deriv f)) μ := by
  have h := integrable_iteratedDeriv_of_contDiff_of_ae_mem_Icc
    (μ := μ) (m := 2) hf (by norm_num) hμ
  simpa [iteratedDeriv_succ] using h

end SafeAgents.SharpCurvature.Hypotheses

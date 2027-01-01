import SafeAgents.Measurable.Embed
import Trial.Rules.RoughSharpJensenUniversal

/-!
# Finite-support laws as Mathlib probability measures

This file uses the existing `SafeAgents.Meas.toMeasure` embedding to transport
finite-support expectations and the sharp universal logarithmic Jensen bound to
Bochner integrals.  The main construction is the law of `X ω` when `ω` is drawn
from an arbitrary finitely supported law.
-/

namespace SafeAgents.SharpMeasureBridge

open MeasureTheory
open SafeAgents

/-- The Mathlib measure on `ℝ` obtained by pushing a finite law forward along `X`. -/
noncomputable def finitePushforward {Ω : Type} (law : Meas ℝ Ω) (X : Ω → ℝ) :
    Measure ℝ :=
  (Meas.map X law).toMeasure

/-- Pushforward preserves nonnegativity of finite weights. -/
theorem nonNeg_finiteMap {Ω β : Type} {law : Meas ℝ Ω} (hlaw : Meas.NonNeg law)
    (X : Ω → β) : Meas.NonNeg (Meas.map X law) :=
  Finsupp.mapDomain_nonneg hlaw

/-- The pushforward of a finite probability law is a Mathlib probability measure. -/
theorem isProbabilityMeasure_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) :
    IsProbabilityMeasure (finitePushforward law X) :=
  Meas.isProbabilityMeasure_toMeasure (hlaw.map X)

/-- Bochner integration against the pushed-forward finite measure is the original
finite expectation of the composed integrand.  No measurability assumption on `f`
is needed because the measure is a finite sum of point masses. -/
theorem integral_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂finitePushforward law X = Meas.expect law (fun ω => f (X ω)) := by
  rw [finitePushforward, Meas.integral_toMeasure (nonNeg_finiteMap hlaw X),
    Meas.expect_map]

/-- The mean of the pushed-forward law is the original finite expectation. -/
theorem integral_id_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) :
    ∫ x, x ∂finitePushforward law X = Meas.expect law X := by
  simpa only [id_eq] using integral_finitePushforward hlaw X id

/-- The expected logarithm after pushforward is the original finite expectation
of `Real.log ∘ X`. -/
theorem integral_log_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.NonNeg law) (X : Ω → ℝ) :
    ∫ x, Real.log x ∂finitePushforward law X =
      Meas.expect law (fun ω => Real.log (X ω)) :=
  integral_finitePushforward hlaw X Real.log

/-- Every point in the support of a finite image law comes from the original support. -/
theorem exists_of_mem_support_finiteMap {Ω β : Type} {law : Meas ℝ Ω} {X : Ω → β}
    {x : β} (hx : x ∈ (Meas.map X law).support) :
    ∃ ω ∈ law.support, X ω = x := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support hx)

/-- Almost every point for the measure associated to a finite law lies in its
finite support. -/
theorem ae_mem_support_toMeasure {α : Type} [MeasurableSpace α]
    [MeasurableSingletonClass α] (law : Meas ℝ α) :
    ∀ᵐ x ∂law.toMeasure, x ∈ law.support := by
  rw [Meas.toMeasure_eq_sum, ae_finsetSum_measure_iff]
  intro a ha
  apply Measure.ae_smul_measure
  change (law.support : Set α) ∈ ae (Measure.dirac a)
  exact (mem_ae_dirac_iff law.support.measurableSet).2 ha

/-- Support bounds for a finite real law hold almost everywhere for its associated
Mathlib measure. -/
theorem ae_toMeasure_of_support_bounds {law : Meas ℝ ℝ} {m M : ℝ}
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    ∀ᵐ x ∂law.toMeasure, m ≤ x ∧ x ≤ M := by
  filter_upwards [ae_mem_support_toMeasure law] with x hx
  exact hX x hx

/-- A finite probability law supported in `[m,M]` gives mass one to that interval. -/
theorem toMeasure_Icc_eq_one {law : Meas ℝ ℝ} (hlaw : Meas.IsProb law) {m M : ℝ}
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    law.toMeasure (Set.Icc m M) = 1 := by
  have : IsProbabilityMeasure law.toMeasure := Meas.isProbabilityMeasure_toMeasure hlaw
  apply (mem_ae_iff_prob_eq_one (μ := law.toMeasure) (s := Set.Icc m M)
    measurableSet_Icc).1
  exact ae_toMeasure_of_support_bounds hX

/-- Support bounds for `X` hold almost everywhere under its pushed-forward measure. -/
theorem ae_finitePushforward_of_support_bounds {Ω : Type} {law : Meas ℝ Ω}
    {X : Ω → ℝ} {m M : ℝ}
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    ∀ᵐ x ∂finitePushforward law X, m ≤ x ∧ x ≤ M := by
  filter_upwards [ae_mem_support_toMeasure (Meas.map X law)] with x hx
  obtain ⟨ω, hω, rfl⟩ := exists_of_mem_support_finiteMap hx
  exact hX ω hω

/-- The pushed-forward finite probability measure assigns mass one to `[m,M]`. -/
theorem finitePushforward_Icc_eq_one {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    finitePushforward law X (Set.Icc m M) = 1 := by
  have : IsProbabilityMeasure (finitePushforward law X) :=
    isProbabilityMeasure_finitePushforward hlaw X
  apply (mem_ae_iff_prob_eq_one (μ := finitePushforward law X) (s := Set.Icc m M)
    measurableSet_Icc).1
  exact ae_finitePushforward_of_support_bounds hX

/-- **Universal sharp Jensen bound for a finite real law as a Mathlib measure.** -/
theorem integral_log_gap_le_optimal_toMeasure {law : Meas ℝ ℝ}
    (hlaw : Meas.IsProb law) {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    Real.log (∫ x, x ∂law.toMeasure) - ∫ x, Real.log x ∂law.toMeasure ≤
      SharpTwoPoint.optimalLogGap m M := by
  rw [Meas.integral_toMeasure hlaw.1 (fun x => x),
    Meas.integral_toMeasure hlaw.1 (fun x => Real.log x)]
  exact SharpUniversal.expect_log_gap_le_optimal hlaw hm hM hX

/-- **Universal sharp Jensen bound after pushing an arbitrary finite law forward
to `ℝ`.**  Both integrals are interpreted using the usual Borel measure space on `ℝ`. -/
theorem integral_log_gap_le_optimal_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (∫ x, x ∂finitePushforward law X) -
        ∫ x, Real.log x ∂finitePushforward law X ≤
      SharpTwoPoint.optimalLogGap m M := by
  rw [integral_id_finitePushforward hlaw.1, integral_log_finitePushforward hlaw.1]
  exact SharpUniversal.expect_log_gap_le_optimal hlaw hm hM hX

/-- A finite probability law pushed forward to `ℝ`, packaged as a
`MeasureTheory.ProbabilityMeasure`. -/
noncomputable def finiteProbabilityPushforward {Ω : Type} (law : Meas ℝ Ω)
    (X : Ω → ℝ) (hlaw : Meas.IsProb law) : ProbabilityMeasure ℝ :=
  ⟨finitePushforward law X, isProbabilityMeasure_finitePushforward hlaw X⟩

@[simp] theorem coe_finiteProbabilityPushforward {Ω : Type} (law : Meas ℝ Ω)
    (X : Ω → ℝ) (hlaw : Meas.IsProb law) :
    (finiteProbabilityPushforward law X hlaw : Measure ℝ) = finitePushforward law X :=
  rfl

/-- The universal sharp Jensen bound for the packaged `ProbabilityMeasure`. -/
theorem integral_log_gap_le_optimal_finiteProbabilityPushforward {Ω : Type}
    {law : Meas ℝ Ω} (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (∫ x, x ∂(finiteProbabilityPushforward law X hlaw : Measure ℝ)) -
        ∫ x, Real.log x ∂(finiteProbabilityPushforward law X hlaw : Measure ℝ) ≤
      SharpTwoPoint.optimalLogGap m M :=
  integral_log_gap_le_optimal_finitePushforward hlaw X hm hM hX

/-- The positive-`ζ` additive-level bound for a finite real law as a Mathlib measure. -/
theorem integral_levelI_gap_le_optimal_toMeasure {law : Meas ℝ ℝ}
    (hlaw : Meas.IsProb law) {m M ζ : ℝ} (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hX : ∀ x ∈ law.support, m ≤ x ∧ x ≤ M) :
    levelI ζ (∫ x, x ∂law.toMeasure) - ∫ x, levelI ζ x ∂law.toMeasure ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [Meas.integral_toMeasure hlaw.1 (fun x => x),
    Meas.integral_toMeasure hlaw.1 (fun x => levelI ζ x)]
  exact SharpUniversal.expect_levelI_gap_le_optimal hlaw hζ hm hM hX

/-- The positive-`ζ` additive-level bound after pushforward to `ℝ`. -/
theorem integral_levelI_gap_le_optimal_finitePushforward {Ω : Type} {law : Meas ℝ Ω}
    (hlaw : Meas.IsProb law) (X : Ω → ℝ) {m M ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    levelI ζ (∫ x, x ∂finitePushforward law X) -
        ∫ x, levelI ζ x ∂finitePushforward law X ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [integral_id_finitePushforward hlaw.1,
    integral_finitePushforward hlaw.1 X (levelI ζ)]
  exact SharpUniversal.expect_levelI_gap_le_optimal hlaw hζ hm hM hX

/-- The two-point measure with weight `1-q` at `m` and weight `q` at `M`. -/
noncomputable def endpointDiracMeasure (m M q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac m + ENNReal.ofReal q • Measure.dirac M

/-- Integration against the explicit two-Dirac measure is the weighted two-term sum. -/
theorem integral_endpointDiracMeasure {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂endpointDiracMeasure m M q = (1 - q) * f m + q * f M := by
  rw [endpointDiracMeasure, MeasureTheory.integral_add_measure
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.2 hq1), ENNReal.toReal_ofReal hq0,
    smul_eq_mul, smul_eq_mul]

/-- The explicit two-Dirac measure is a probability measure for `q ∈ [0,1]`. -/
theorem isProbabilityMeasure_endpointDiracMeasure {m M q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (endpointDiracMeasure m M q) := by
  refine ⟨by
    rw [endpointDiracMeasure, add_apply, smul_apply, smul_apply,
      MeasureTheory.measure_univ, MeasureTheory.measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 hq1) hq0,
      sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Both Dirac points lie in `[m,M]`, so the two-Dirac measure is supported there. -/
theorem ae_endpointDiracMeasure_mem_Icc {m M q : ℝ} (hM : m < M) :
    ∀ᵐ x ∂endpointDiracMeasure m M q, x ∈ Set.Icc m M := by
  rw [endpointDiracMeasure, MeasureTheory.ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure
      ((ae_dirac_iff measurableSet_Icc).2 (by simp [hM.le])) _,
    Measure.ae_smul_measure
      ((ae_dirac_iff measurableSet_Icc).2 (by simp [hM.le])) _⟩

/-- The explicit two-Dirac probability measure assigns mass one to `[m,M]`. -/
theorem endpointDiracMeasure_Icc_eq_one {m M q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM : m < M) :
    endpointDiracMeasure m M q (Set.Icc m M) = 1 := by
  have : IsProbabilityMeasure (endpointDiracMeasure m M q) :=
    isProbabilityMeasure_endpointDiracMeasure hq0 hq1
  apply (mem_ae_iff_prob_eq_one (μ := endpointDiracMeasure m M q) (s := Set.Icc m M)
    measurableSet_Icc).1
  exact ae_endpointDiracMeasure_mem_Icc hM

/-- The canonical two-Dirac measure attains the sharp universal logarithmic gap. -/
theorem integral_log_gap_endpointDiracMeasure_optimalWeight {m M : ℝ}
    (hm : 0 < m) (hM : m < M) :
    Real.log (∫ x, x ∂endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M)) -
        ∫ x, Real.log x ∂endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M) =
      SharpTwoPoint.optimalLogGap m M := by
  rw [integral_endpointDiracMeasure (SharpTwoPoint.optimalWeight_nonneg hm hM)
      (SharpTwoPoint.optimalWeight_le_one hm hM) (fun x => x),
    integral_endpointDiracMeasure (SharpTwoPoint.optimalWeight_nonneg hm hM)
      (SharpTwoPoint.optimalWeight_le_one hm hM) (fun x => Real.log x)]
  exact SharpTwoPoint.weighted_log_gap_optimalWeight hm hM

/-- Sharpness package for the explicit two-Dirac probability measure: it is a
probability measure, assigns mass one to `[m,M]`, and attains the optimal gap. -/
theorem optimalEndpointDiracMeasure_attains {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure
        (endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M)) ∧
      endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M) (Set.Icc m M) = 1 ∧
      Real.log (∫ x, x ∂endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M)) -
          ∫ x, Real.log x ∂endpointDiracMeasure m M (SharpTwoPoint.optimalWeight m M) =
        SharpTwoPoint.optimalLogGap m M := by
  have hq0 := SharpTwoPoint.optimalWeight_nonneg hm hM
  have hq1 := SharpTwoPoint.optimalWeight_le_one hm hM
  exact ⟨isProbabilityMeasure_endpointDiracMeasure hq0 hq1,
    endpointDiracMeasure_Icc_eq_one hq0 hq1 hM,
    integral_log_gap_endpointDiracMeasure_optimalWeight hm hM⟩

end SafeAgents.SharpMeasureBridge

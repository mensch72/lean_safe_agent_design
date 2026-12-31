import Trial.Power.UncertainLearning

/-!
# Bayesian updating on a general measurable model space

The prior is an arbitrary measure on an arbitrary measurable space.  Likelihoods are
`ℝ≥0`-valued, so their normalized densities are finite; the seen chance is the real
Bochner integral of the likelihood.  At zero seen chance the posterior defined here is
the zero measure, just as the finite and countable definitions return the zero belief.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace SafeAgents.Uncertain.General

variable {M O O' : Type} [MeasurableSpace M]

/-- The probability of an observation under a measure-valued prior and a nonnegative
likelihood.  Its coercion to `ℝ` is definitionally the Bochner integral. -/
noncomputable def seenChanceIntegral (μ : Measure M) (l : M → O → ℝ≥0) (o : O) : ℝ≥0 :=
  ⟨∫ m, (l m o : ℝ) ∂μ, integral_nonneg fun m => (l m o).coe_nonneg⟩

/-- The Bayes posterior as a measure with density `l m o / Z o` with respect to `μ`.
If `Z o = 0`, this is the zero measure, not a probability measure. -/
noncomputable def posteriorIntegral (μ : Measure M) (l : M → O → ℝ≥0) (o : O) : Measure M :=
  μ.withDensity fun m => ((l m o / seenChanceIntegral μ l o : ℝ≥0) : ℝ≥0∞)

@[simp] theorem coe_seenChanceIntegral (μ : Measure M) (l : M → O → ℝ≥0) (o : O) :
    (seenChanceIntegral μ l o : ℝ) = ∫ m, (l m o : ℝ) ∂μ :=
  rfl

/-- Null evidence gives the zero measure.  In particular, no normalization convention can
make this definition a probability measure in that case. -/
theorem posteriorIntegral_eq_zero_of_seenChance_eq_zero {μ : Measure M} {l : M → O → ℝ≥0}
    {o : O} (ho : seenChanceIntegral μ l o = 0) : posteriorIntegral μ l o = 0 := by
  simp [posteriorIntegral, ho]

/-- Null evidence is an actual obstruction to probabilistic Bayesian updating. -/
theorem not_isProbabilityMeasure_posteriorIntegral_of_seenChance_eq_zero
    {μ : Measure M} {l : M → O → ℝ≥0} {o : O}
    (ho : seenChanceIntegral μ l o = 0) :
    ¬ IsProbabilityMeasure (posteriorIntegral μ l o) := by
  rw [posteriorIntegral_eq_zero_of_seenChance_eq_zero ho]
  intro h
  have hu := h.measure_univ
  simp at hu

/-- At positive seen chance, Bayesian updating preserves probability measures.  The
integrability hypothesis is exactly what identifies the Bochner normalizer with the
`lintegral` occurring in `withDensity_apply`. -/
theorem isProbabilityMeasure_posteriorIntegral {μ : Measure M} [IsProbabilityMeasure μ]
    {l : M → O → ℝ≥0} {o : O}
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (ho : seenChanceIntegral μ l o ≠ 0) :
    IsProbabilityMeasure (posteriorIntegral μ l o) := by
  refine ⟨?_⟩
  rw [posteriorIntegral, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hdiv : Integrable (fun m => ((l m o / seenChanceIntegral μ l o : ℝ≥0) : ℝ)) μ := by
    apply (hli.div_const (seenChanceIntegral μ l o : ℝ)).congr
    filter_upwards with m
    simp
  rw [lintegral_coe_eq_integral _ hdiv]
  have hzero : (seenChanceIntegral μ l o : ℝ) ≠ 0 := by exact_mod_cast ho
  simp only [NNReal.coe_div, integral_div]
  rw [← coe_seenChanceIntegral μ l o, div_self hzero, ENNReal.ofReal_one]

/-- The real Bayes identity.  No positivity or integrability assumption on `f` is needed:
Mathlib's Bochner integral is linear under multiplication by a fixed scalar, and at zero
seen chance both sides are zero by the zero-measure/division-by-zero conventions. -/
theorem integral_posteriorIntegral {μ : Measure M} {l : M → O → ℝ≥0} {o : O}
    (hl : Measurable fun m => l m o) (f : M → ℝ) :
    (∫ m, f m ∂posteriorIntegral μ l o) =
      (∫ m, (l m o : ℝ) * f m ∂μ) / (seenChanceIntegral μ l o : ℝ) := by
  rw [posteriorIntegral,
    integral_withDensity_eq_integral_smul₀ (hl.div_const _).aemeasurable]
  simp only [NNReal.smul_def, NNReal.coe_div, smul_eq_mul]
  rw [show (fun m => ((l m o : ℝ) / (seenChanceIntegral μ l o : ℝ)) * f m) =
      (fun m => ((l m o : ℝ) * f m) / (seenChanceIntegral μ l o : ℝ)) by
    funext m
    ring]
  exact integral_div _ _

/-- The multiplied form of the Bayes identity, including null evidence.  Integrality and
nonnegativity of the likelihood imply that it vanishes almost everywhere when its integral
is zero, so the weighted integral on the right vanishes too. -/
theorem seenChance_mul_integral_posteriorIntegral {μ : Measure M} {l : M → O → ℝ≥0} {o : O}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ) (f : M → ℝ) :
    (seenChanceIntegral μ l o : ℝ) * (∫ m, f m ∂posteriorIntegral μ l o) =
      ∫ m, (l m o : ℝ) * f m ∂μ := by
  by_cases ho : seenChanceIntegral μ l o = 0
  · have hreal : (seenChanceIntegral μ l o : ℝ) = 0 := by exact_mod_cast ho
    have hintegral : (∫ m, (l m o : ℝ) ∂μ) = 0 := by
      rwa [coe_seenChanceIntegral] at hreal
    have hae : (fun m => (l m o : ℝ)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun m => (l m o).coe_nonneg) hli).1 hintegral
    rw [ho, posteriorIntegral_eq_zero_of_seenChance_eq_zero ho]
    simp only [NNReal.coe_zero, zero_mul, integral_zero_measure]
    exact (integral_eq_zero_of_ae (hae.mono fun m hm => by simp [hm])).symm
  · have hreal : (seenChanceIntegral μ l o : ℝ) ≠ 0 := by exact_mod_cast ho
    rw [integral_posteriorIntegral hl f]
    field_simp

/-- The likelihood of a pair of successive observations.  The second likelihood may depend
on the first observation and on the model. -/
noncomputable def seqLikelihoodIntegral (l : M → O → ℝ≥0) (l' : O → M → O' → ℝ≥0) :
    M → O × O' → ℝ≥0 :=
  fun m x => l m x.1 * l' x.1 m x.2

/-- The seen chance of two successive observations factors into the first seen chance and
the conditional second seen chance. -/
theorem seenChance_seqIntegral {μ : Measure M} {l : M → O → ℝ≥0}
    {l' : O → M → O' → ℝ≥0} {o : O} {o' : O'}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (ho : seenChanceIntegral μ l o ≠ 0) :
    (seenChanceIntegral μ l o : ℝ) *
        (seenChanceIntegral (posteriorIntegral μ l o) (l' o) o' : ℝ) =
      (seenChanceIntegral μ (seqLikelihoodIntegral l l') (o, o') : ℝ) := by
  have h := integral_posteriorIntegral (μ := μ) (l := l) (o := o) hl
    (fun m => (l' o m o' : ℝ))
  have hreal : (seenChanceIntegral μ l o : ℝ) ≠ 0 := by exact_mod_cast ho
  simp only [coe_seenChanceIntegral, seqLikelihoodIntegral, NNReal.coe_mul]
  rw [h]
  rw [← coe_seenChanceIntegral μ l o]
  field_simp

/-- Two successive Bayesian updates agree with the update by the joint likelihood, provided
both observations have positive seen chance. -/
theorem posteriorIntegral_seq {μ : Measure M} {l : M → O → ℝ≥0}
    {l' : O → M → O' → ℝ≥0} {o : O} {o' : O'}
    (hl : Measurable fun m => l m o)
    (hli : Integrable (fun m => (l m o : ℝ)) μ)
    (hl' : Measurable fun m => l' o m o')
    (ho : seenChanceIntegral μ l o ≠ 0)
    (ho' : seenChanceIntegral (posteriorIntegral μ l o) (l' o) o' ≠ 0) :
    posteriorIntegral (posteriorIntegral μ l o) (l' o) o' =
      posteriorIntegral μ (seqLikelihoodIntegral l l') (o, o') := by
  have hseen := seenChance_seqIntegral (μ := μ) (l := l) (l' := l') (o := o) (o' := o')
    hl hli ho
  have hseenNN : seenChanceIntegral μ l o *
      seenChanceIntegral (posteriorIntegral μ l o) (l' o) o' =
      seenChanceIntegral μ (seqLikelihoodIntegral l l') (o, o') := by
    exact_mod_cast hseen
  change (μ.withDensity fun m =>
      ((l m o / seenChanceIntegral μ l o : ℝ≥0) : ℝ≥0∞)).withDensity
      (fun m => ((l' o m o' /
        seenChanceIntegral (posteriorIntegral μ l o) (l' o) o' : ℝ≥0) : ℝ≥0∞)) =
    μ.withDensity fun m => ((seqLikelihoodIntegral l l' m (o, o') /
      seenChanceIntegral μ (seqLikelihoodIntegral l l') (o, o') : ℝ≥0) : ℝ≥0∞)
  rw [← withDensity_mul _ (hl.div_const _).coe_nnreal_ennreal
    (hl'.div_const _).coe_nnreal_ennreal]
  congr 1
  funext m
  have hpoint : (l m o / seenChanceIntegral μ l o) *
      (l' o m o' / seenChanceIntegral (posteriorIntegral μ l o) (l' o) o') =
      (l m o * l' o m o') /
        seenChanceIntegral μ (seqLikelihoodIntegral l l') (o, o') := by
    rw [← hseenNN]
    field_simp
  simp only [Pi.mul_apply, seqLikelihoodIntegral]
  exact_mod_cast hpoint

/-- A measurable likelihood bounded by one is integrable against a probability prior.
This discharges the explicit integrability hypothesis in the main Bayes theorems for the
usual case of probabilistic likelihoods. -/
theorem integrable_likelihood_of_le_one {μ : Measure M} [IsProbabilityMeasure μ]
    {l : M → O → ℝ≥0} {o : O} (hl : Measurable fun m => l m o)
    (hlo : ∀ m, l m o ≤ 1) : Integrable (fun m => (l m o : ℝ)) μ := by
  refine (integrable_const (1 : ℝ)).mono' hl.coe_nnreal_real.aestronglyMeasurable ?_
  filter_upwards with m
  rw [Real.norm_eq_abs, abs_of_nonneg (l m o).coe_nonneg]
  exact_mod_cast hlo m

end SafeAgents.Uncertain.General

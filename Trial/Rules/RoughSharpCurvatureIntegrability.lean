import Trial.Rules.RoughSharpCurvatureHypotheses
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrability infrastructure for the second-order Taylor remainder

The basic moment lemmas are in `SafeAgents.SharpCurvature.Hypotheses`.  This
module supplies the additional facts needed for the integral form of Taylor's
theorem: the affine argument stays in the supporting interval, and the
one- and two-variable remainder integrands are continuous, hence integrable.
-/

namespace SafeAgents.SharpCurvaturePeano.Integrability

open MeasureTheory Set Function
open scoped ContDiff Interval
open SafeAgents.SharpMeasureVariance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The integrand in the second-order Taylor formula with integral remainder,
parameterized by the evaluation point `x` and the Taylor parameter `s`. -/
noncomputable def remainderIntegrand (f : ℝ → ℝ) (c x s : ℝ) : ℝ :=
  (1 - s) * (x - c) ^ 2 * deriv (deriv f) (c + s * (x - c))

/-- The Taylor remainder after integrating out the Taylor parameter `s`. -/
noncomputable def averagedRemainder (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, remainderIntegrand f c x s

/-- The affine Taylor argument is a convex combination of `c` and `x`. -/
theorem affine_arg_mem_Icc {a b c x s : ℝ} (hc : c ∈ Icc a b)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc (0 : ℝ) 1) :
    c + s * (x - c) ∈ Icc a b := by
  simpa only [smul_eq_mul] using
    (convex_Icc a b).add_smul_sub_mem hc hx hs

/-- The second derivative is continuous for a globally `C²` function. -/
theorem continuous_deriv_deriv_of_contDiff_two {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) := by
  have h := hf.continuous_iteratedDeriv 2 (by norm_num)
  simpa [iteratedDeriv_succ] using h

/-- The uncurried Taylor integrand is continuous for a globally `C²` function. -/
theorem continuous_remainderIntegrand_uncurry {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) :
    Continuous (Function.uncurry (remainderIntegrand f c)) := by
  have hsecond := continuous_deriv_deriv_of_contDiff_two hf
  unfold remainderIntegrand Function.uncurry
  fun_prop

/-- Integrating the Taylor parameter out preserves continuity when `f` is
globally `C²`. -/
theorem continuous_averagedRemainder {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) : Continuous (averagedRemainder f c) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_remainderIntegrand_uncurry hf c) 0 1

/-- Compact almost-everywhere support makes the averaged Taylor remainder
integrable for a globally `C²` function. -/
theorem integrable_averagedRemainder_of_contDiff_two {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (averagedRemainder f c) μ :=
  SafeAgents.SharpCurvature.Hypotheses.integrable_of_continuousOn_of_ae_mem_Icc
    (continuous_averagedRemainder hf c).continuousOn hμ

/-- For each fixed Taylor parameter, compact support makes the remainder
integrand integrable for a globally `C²` function. -/
theorem integrable_remainderIntegrand_of_contDiff_two {f : ℝ → ℝ} {a b c s : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (fun x => remainderIntegrand f c x s) μ := by
  apply SafeAgents.SharpCurvature.Hypotheses.integrable_of_continuousOn_of_ae_mem_Icc
    _ hμ
  exact (continuous_remainderIntegrand_uncurry hf c).comp
    (continuous_id.prodMk continuous_const) |>.continuousOn

/-- On an open domain, a `C²` hypothesis gives continuity of the global second
derivative (unlike a bare `ContDiffOn` hypothesis on a closed interval). -/
theorem continuousOn_deriv_deriv_of_contDiffOn_open {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) :
    ContinuousOn (deriv (deriv f)) s := by
  have hfirst : ContDiffOn ℝ 1 (deriv f) s :=
    hf.deriv_of_isOpen hs (by norm_num)
  exact hfirst.continuousOn_deriv_of_isOpen hs (by norm_num)

/-- The two-variable Taylor integrand is continuous on the compact parameter
rectangle when the open domain contains the supporting interval. -/
theorem continuousOn_remainderIntegrand_uncurry_of_contDiffOn_open
    {f : ℝ → ℝ} {s : Set ℝ} {a b c : ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (hsub : Icc a b ⊆ s) (hc : c ∈ Icc a b) :
    ContinuousOn (Function.uncurry (remainderIntegrand f c))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
  have hsecond := continuousOn_deriv_deriv_of_contDiffOn_open hs hf
  have harg : ContinuousOn (fun p : ℝ × ℝ => c + p.2 * (p.1 - c))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => c + p.2 * (p.1 - c))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) s := by
    intro p hp
    exact hsub (affine_arg_mem_Icc hc hp.1 hp.2)
  have hpoly : ContinuousOn
      (fun p : ℝ × ℝ => (1 - p.2) * (p.1 - c) ^ 2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) := by fun_prop
  exact hpoly.mul (hsecond.comp harg hmaps)

/-- For each fixed Taylor parameter in `[0,1]`, the remainder integrand is
integrable under compact support when `f` is `C²` on an open domain containing
that support. -/
theorem integrable_remainderIntegrand_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c s : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b)
    (hs : s ∈ Icc (0 : ℝ) 1) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (fun x => remainderIntegrand f c x s) μ := by
  apply SafeAgents.SharpCurvature.Hypotheses.integrable_of_continuousOn_of_ae_mem_Icc
    _ hμ
  have hsecond := continuousOn_deriv_deriv_of_contDiffOn_open hu hf
  have harg : ContinuousOn (fun x : ℝ => c + s * (x - c)) (Icc a b) := by fun_prop
  have hmaps : MapsTo (fun x : ℝ => c + s * (x - c)) (Icc a b) u := by
    intro x hx
    exact hsub (affine_arg_mem_Icc hc hx hs)
  have hpoly : ContinuousOn (fun x : ℝ => (1 - s) * (x - c) ^ 2) (Icc a b) := by
    fun_prop
  exact hpoly.mul (hsecond.comp harg hmaps)

/-- The uncurried remainder is integrable on the product of the supporting
interval with the Taylor-parameter interval.  This is the compact-rectangle
bound needed before applying Fubini. -/
theorem integrableOn_remainderIntegrand_prod_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b) :
    IntegrableOn (Function.uncurry (remainderIntegrand f c))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) (μ.prod volume) := by
  have hcont := continuousOn_remainderIntegrand_uncurry_of_contDiffOn_open hu hf hsub hc
  have hfin : (μ.prod volume) (Icc a b ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)
  exact hcont.integrableOn_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc) Subset.rfl hfin

/-- Restricted-product form of the preceding rectangle integrability theorem. -/
theorem integrable_remainderIntegrand_restrict_prod_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b) :
    Integrable (Function.uncurry (remainderIntegrand f c))
      ((μ.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact integrableOn_remainderIntegrand_prod_of_contDiffOn_open hu hf hsub hc

/-- Almost-everywhere support removes the restriction on `μ`.  The resulting
measure is exactly the one occurring when the inner interval integral over
`[0,1]` is rewritten as a set integral for Fubini. -/
theorem integrable_remainderIntegrand_prod_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (Function.uncurry (remainderIntegrand f c))
      (μ.prod (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
  have h := integrable_remainderIntegrand_restrict_prod_of_contDiffOn_open
    (μ := μ) hu hf hsub hc
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at h
  simpa only [Set.uIoc_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] using h

/-- Outer `μ`-integrability of the averaged remainder follows from the product
integrability theorem, even when `f` is only known to be `C²` on an open domain
containing the compact support. -/
theorem integrable_averagedRemainder_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable (averagedRemainder f c) μ := by
  have h := (integrable_remainderIntegrand_prod_of_contDiffOn_open
    (μ := μ) hu hf hsub hc hμ).integral_prod_left
  change Integrable (fun x => ∫ s in (0 : ℝ)..1, remainderIntegrand f c x s) μ
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    Set.uIoc_of_le zero_le_one, Function.uncurry_apply_pair] using h

/-- Fubini for the Taylor remainder integrand.  No Taylor expansion is used
here; the sole analytic input is the product integrability proved above. -/
theorem integral_averagedRemainder_swap_of_contDiffOn_open
    {f : ℝ → ℝ} {u : Set ℝ} {a b c : ℝ} (hu : IsOpen u)
    (hf : ContDiffOn ℝ 2 f u) (hsub : Icc a b ⊆ u) (hc : c ∈ Icc a b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    (∫ x, averagedRemainder f c x ∂μ) =
      ∫ s in (0 : ℝ)..1, (∫ x, remainderIntegrand f c x s ∂μ) := by
  have h := MeasureTheory.integral_integral_swap
    (integrable_remainderIntegrand_prod_of_contDiffOn_open
      (μ := μ) hu hf hsub hc hμ)
  change (∫ x, (∫ s in Set.uIoc (0 : ℝ) 1, remainderIntegrand f c x s) ∂μ) =
    ∫ s in Set.uIoc (0 : ℝ) 1, (∫ x, remainderIntegrand f c x s ∂μ) at h
  simpa only [averagedRemainder, intervalIntegral.integral_of_le zero_le_one,
    Set.uIoc_of_le zero_le_one] using h

end SafeAgents.SharpCurvaturePeano.Integrability

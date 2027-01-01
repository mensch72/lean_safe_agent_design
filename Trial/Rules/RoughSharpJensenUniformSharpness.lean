import Trial.Rules.RoughSharpJensenMeasureVariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Small-spread sharpness for non-atomic uniform laws
-/

namespace SafeAgents.SharpMeasureVarianceOneSidedUniform

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Interval ENNReal

noncomputable section

/-- Lebesgue measure conditioned on a closed interval. -/
noncomputable def uniformLaw (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc a b)

theorem volume_Icc_ne_zero {a b : ℝ} (hab : a < b) :
    volume (Set.Icc a b) ≠ 0 := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)

theorem volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- A nondegenerate interval carries a uniform probability law. -/
theorem uniformLaw_isProbabilityMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformLaw a b) := by
  constructor
  change ProbabilityTheory.cond volume (Set.Icc a b) Set.univ = 1
  rw [ProbabilityTheory.cond_apply' MeasurableSet.univ]
  simp only [Set.inter_univ]
  exact ENNReal.inv_mul_cancel (volume_Icc_ne_zero hab) (volume_Icc_ne_top a b)

/-- Integration against the uniform law is the interval average. -/
theorem integral_uniformLaw {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformLaw a b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [uniformLaw, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

/-- The uniform law is almost-everywhere supported on its interval. -/
theorem ae_uniformLaw_mem_Icc (a b : ℝ) :
    ∀ᵐ x ∂uniformLaw a b, x ∈ Set.Icc a b :=
  ProbabilityTheory.ae_cond_mem measurableSet_Icc

/-- The conditioned Lebesgue law has no atoms. -/
theorem uniformLaw_singleton (a b x : ℝ) : uniformLaw a b {x} = 0 := by
  unfold uniformLaw
  exact ProbabilityTheory.cond_absolutelyContinuous (Real.volume_singleton)

/-- Exact mean of a nondegenerate uniform interval law. -/
theorem mean_uniformLaw {a b : ℝ} (hab : a < b) :
    SharpMeasureVariance.mean (uniformLaw a b) = (a + b) / 2 := by
  rw [SharpMeasureVariance.mean, integral_uniformLaw hab, integral_id]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- Exact second moment of a nondegenerate uniform interval law. -/
theorem integral_sq_uniformLaw {a b : ℝ} (hab : a < b) :
    (∫ x, x ^ 2 ∂uniformLaw a b) = (a ^ 2 + a * b + b ^ 2) / 3 := by
  rw [integral_uniformLaw hab, integral_pow 2]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- Exact expected logarithm of a nondegenerate uniform interval law. -/
theorem integral_log_uniformLaw {a b : ℝ} (hab : a < b) :
    (∫ x, Real.log x ∂uniformLaw a b) =
      (b * Real.log b - a * Real.log a - b + a) / (b - a) := by
  rw [integral_uniformLaw hab, integral_log]
  field_simp [(sub_pos.mpr hab).ne']

/-- Exact logarithmic Jensen gap of a nondegenerate uniform interval law. -/
theorem logGap_uniformLaw {a b : ℝ} (hab : a < b) :
    SharpMeasureVariance.logGap (uniformLaw a b) =
      Real.log ((a + b) / 2) -
        (b * Real.log b - a * Real.log a - b + a) / (b - a) := by
  rw [SharpMeasureVariance.logGap, mean_uniformLaw hab, integral_log_uniformLaw hab]

/-- Exact centered second moment of a nondegenerate uniform interval law. -/
theorem variance_uniformLaw {a b : ℝ} (hab : a < b) :
    SharpMeasureVariance.variance (uniformLaw a b) = (b - a) ^ 2 / 12 := by
  letI : IsProbabilityMeasure (uniformLaw a b) := uniformLaw_isProbabilityMeasure hab
  rw [SharpMeasureVariance.variance, mean_uniformLaw hab, integral_uniformLaw hab]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun y : ℝ => (y - (a + b) / 2) ^ 3 / 3) ((x - (a + b) / 2) ^ 2) x := by
    intro x _
    have h := (((hasDerivAt_id x).sub_const ((a + b) / 2)).fun_pow 3).div_const 3
    convert h using 1
    · funext y
      simp only [id_eq]
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- The variance of a nondegenerate uniform interval law is strictly positive. -/
theorem variance_uniformLaw_pos {a b : ℝ} (hab : a < b) :
    0 < SharpMeasureVariance.variance (uniformLaw a b) := by
  letI : IsProbabilityMeasure (uniformLaw a b) := uniformLaw_isProbabilityMeasure hab
  rw [variance_uniformLaw hab]
  positivity

/-- The existing two-sided variance bounds squeeze the gap/variance ratio of a
uniform law between the two endpoint constants. -/
theorem logGap_div_variance_uniformLaw_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 / (2 * b ^ 2) ≤
        SharpMeasureVariance.logGap (uniformLaw a b) /
          SharpMeasureVariance.variance (uniformLaw a b) ∧
      SharpMeasureVariance.logGap (uniformLaw a b) /
          SharpMeasureVariance.variance (uniformLaw a b) ≤ 1 / (2 * a ^ 2) := by
  letI : IsProbabilityMeasure (uniformLaw a b) := uniformLaw_isProbabilityMeasure hab
  have h := SharpMeasureVariance.integral_log_gap_variance_bounds_of_ae
    (μ := uniformLaw a b) ha hab (ae_uniformLaw_mem_Icc a b)
  have hv : 0 < SharpMeasureVariance.variance (uniformLaw a b) := variance_uniformLaw_pos hab
  constructor
  · rw [le_div_iff₀ hv]
    convert h.1 using 1 <;> ring
  · rw [div_le_iff₀ hv]
    convert h.2 using 1 <;> ring

/-- Small-spread sharpness at a fixed positive lower endpoint, using non-atomic
uniform laws on `[a, a+r]`. -/
theorem tendsto_logGap_div_variance_uniformLaw_right {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun r : ℝ => SharpMeasureVariance.logGap (uniformLaw a (a + r)) /
        SharpMeasureVariance.variance (uniformLaw a (a + r))) (𝓝[>] 0)
      (𝓝 (1 / (2 * a ^ 2))) := by
  have hcont : ContinuousAt (fun r : ℝ => 1 / (2 * (a + r) ^ 2)) 0 := by
    fun_prop (disch := positivity)
  have hlower : Tendsto (fun r : ℝ => 1 / (2 * (a + r) ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / (2 * a ^ 2))) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := hr
    exact (logGap_div_variance_uniformLaw_bounds ha (by linarith)).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := hr
    exact (logGap_div_variance_uniformLaw_bounds ha (by linarith)).2

/-- Small-spread sharpness at a fixed positive upper endpoint, using non-atomic
uniform laws on `[M-r, M]`. -/
theorem tendsto_logGap_div_variance_uniformLaw_left {M : ℝ} (hM : 0 < M) :
    Tendsto
      (fun r : ℝ => SharpMeasureVariance.logGap (uniformLaw (M - r) M) /
        SharpMeasureVariance.variance (uniformLaw (M - r) M)) (𝓝[>] 0)
      (𝓝 (1 / (2 * M ^ 2))) := by
  have hcont : ContinuousAt (fun r : ℝ => 1 / (2 * (M - r) ^ 2)) 0 := by
    fun_prop (disch := positivity)
  have hupper : Tendsto (fun r : ℝ => 1 / (2 * (M - r) ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / (2 * M ^ 2))) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [Ioo_mem_nhdsGT hM] with r hr
    have hlow : 0 < M - r := by linarith [hr.2]
    have hlt : M - r < M := by linarith [hr.1]
    exact (logGap_div_variance_uniformLaw_bounds hlow hlt).1
  · filter_upwards [Ioo_mem_nhdsGT hM] with r hr
    have hlow : 0 < M - r := by linarith [hr.2]
    have hlt : M - r < M := by linarith [hr.1]
    exact (logGap_div_variance_uniformLaw_bounds hlow hlt).2

/-- No constant smaller than `1 / (2*a^2)` can serve as the upper
variance-bound coefficient at lower endpoint `a`: non-atomic uniform laws
eventually have a strictly larger gap/variance ratio. -/
theorem eventually_logGap_div_variance_uniformLaw_gt {a C : ℝ} (ha : 0 < a)
    (hC : C < 1 / (2 * a ^ 2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      C < SharpMeasureVariance.logGap (uniformLaw a (a + r)) /
        SharpMeasureVariance.variance (uniformLaw a (a + r)) :=
  Filter.Tendsto.eventually_const_lt hC (tendsto_logGap_div_variance_uniformLaw_right ha)

/-- No constant larger than `1 / (2*M^2)` can serve as the lower
variance-bound coefficient at upper endpoint `M`: non-atomic uniform laws
eventually have a strictly smaller gap/variance ratio. -/
theorem eventually_logGap_div_variance_uniformLaw_lt {M C : ℝ} (hM : 0 < M)
    (hC : 1 / (2 * M ^ 2) < C) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      SharpMeasureVariance.logGap (uniformLaw (M - r) M) /
        SharpMeasureVariance.variance (uniformLaw (M - r) M) < C :=
  Filter.Tendsto.eventually_lt_const hC (tendsto_logGap_div_variance_uniformLaw_left hM)

end

end SafeAgents.SharpMeasureVarianceOneSidedUniform

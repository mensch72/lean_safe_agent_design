import Trial.Rules.RoughSharpCurvatureSharpness

/-!
# Necessity of the sharp logarithmic variance constants

The two ratio limits in `RoughSharpCurvatureSharpness` vary one endpoint.  For a
fixed interval, the witnesses used below are restricted eventually to that
interval before applying the assumed universal inequality.
-/

namespace SafeAgents.SharpCurvatureConverse

open Filter MeasureTheory Set
open scoped Topology

open SafeAgents

/-- If the upper logarithmic Jensen--variance inequality holds for every
probability measure supported on the fixed interval `[m,M]`, its constant cannot
be smaller than the curvature constant at the left endpoint. -/
theorem log_upper_constant_necessary {m M A : ℝ} (hm : 0 < m) (hmM : m < M)
    (hupper : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ Icc m M) →
        SharpMeasureVariance.logGap μ ≤ A / 2 * SharpMeasureVariance.variance μ) :
    1 / m ^ 2 ≤ A := by
  have hlim := SharpCurvature.tendsto_logGap_div_variance_equalDiracMixture_upper hm
  have hratio : 1 / (2 * m ^ 2) ≤ A / 2 := by
    apply le_of_tendsto hlim
    have hltM : ∀ᶠ N : ℝ in 𝓝[>] m, N < M :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hmM)
    have hleM : ∀ᶠ N : ℝ in 𝓝[>] m, N ≤ M := hltM.mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin (a := m) (s := Ioi m), hleM] with N hmN hNM
    change m < N at hmN
    letI : IsProbabilityMeasure (SharpMeasure.diracMixture m N (1 / 2 : ℝ)) :=
      SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)
    have hsupport : ∀ᵐ x ∂SharpMeasure.diracMixture m N (1 / 2 : ℝ), x ∈ Icc m M := by
      filter_upwards [SharpMeasure.ae_diracMixture_mem_Icc
        (m := m) (M := N) (q := (1 / 2 : ℝ)) hmN] with x hx
      exact ⟨hx.1, hx.2.trans hNM⟩
    have h := hupper (SharpMeasure.diracMixture m N (1 / 2 : ℝ)) hsupport
    have hv : 0 < SharpMeasureVariance.variance
        (SharpMeasure.diracMixture m N (1 / 2 : ℝ)) :=
      SharpCurvature.variance_diracMixture_pos hmN (by norm_num) (by norm_num)
    exact (div_le_iff₀ hv).2 h
  calc
    1 / m ^ 2 = 2 * (1 / (2 * m ^ 2)) := by field_simp [hm.ne']
    _ ≤ 2 * (A / 2) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = A := by ring

/-- If the lower logarithmic Jensen--variance inequality holds for every
probability measure supported on the fixed interval `[m,M]`, its constant cannot
exceed the curvature constant at the right endpoint. -/
theorem log_lower_constant_necessary {m M B : ℝ} (hm : 0 < m) (hmM : m < M)
    (hlower : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ Icc m M) →
        B / 2 * SharpMeasureVariance.variance μ ≤ SharpMeasureVariance.logGap μ) :
    B ≤ 1 / M ^ 2 := by
  have hM : 0 < M := hm.trans hmM
  have hlim := SharpCurvature.tendsto_logGap_div_variance_equalDiracMixture_lower hM
  have hratio : B / 2 ≤ 1 / (2 * M ^ 2) := by
    apply ge_of_tendsto hlim
    have hgtm : ∀ᶠ N : ℝ in 𝓝[<] M, m < N :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hmM)
    have hgem : ∀ᶠ N : ℝ in 𝓝[<] M, m ≤ N := hgtm.mono fun _ h => h.le
    filter_upwards [self_mem_nhdsWithin (a := M) (s := Iio M), hgem] with N hNM hmN
    change N < M at hNM
    letI : IsProbabilityMeasure (SharpMeasure.diracMixture N M (1 / 2 : ℝ)) :=
      SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)
    have hsupport : ∀ᵐ x ∂SharpMeasure.diracMixture N M (1 / 2 : ℝ), x ∈ Icc m M := by
      filter_upwards [SharpMeasure.ae_diracMixture_mem_Icc
        (m := N) (M := M) (q := (1 / 2 : ℝ)) hNM] with x hx
      exact ⟨hmN.trans hx.1, hx.2⟩
    have h := hlower (SharpMeasure.diracMixture N M (1 / 2 : ℝ)) hsupport
    have hv : 0 < SharpMeasureVariance.variance
        (SharpMeasure.diracMixture N M (1 / 2 : ℝ)) :=
      SharpCurvature.variance_diracMixture_pos hNM (by norm_num) (by norm_num)
    exact (le_div_iff₀ hv).2 h
  calc
    B = 2 * (B / 2) := by ring
    _ ≤ 2 * (1 / (2 * M ^ 2)) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = 1 / M ^ 2 := by field_simp [hM.ne']

end SafeAgents.SharpCurvatureConverse

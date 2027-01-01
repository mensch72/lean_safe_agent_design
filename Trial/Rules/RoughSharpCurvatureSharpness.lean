import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# Sharpness of the logarithmic variance constants on two-point laws

For a nondegenerate two-point law, the exact gap/variance ratio is squeezed
between `1 / (2 * M ^ 2)` and `1 / (2 * m ^ 2)`.  Letting the upper endpoint
approach the lower one, or conversely, proves that neither constant can be
improved.  The argument uses the arbitrary-measure variance bounds only as a
squeeze; it does not require an asymptotic expansion of the logarithm.
-/

namespace SafeAgents.SharpCurvature

open Filter MeasureTheory Set
open scoped Topology

open SafeAgents

/-- The exact gap/variance ratio of a two-point Dirac mixture. -/
theorem logGap_div_variance_diracMixture {m M q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M q) /
        SharpMeasureVariance.variance (SharpMeasure.diracMixture m M q) =
      (Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M)) /
        (q * (1 - q) * (M - m) ^ 2) := by
  rw [SharpMeasureVariance.logGap_diracMixture hq0 hq1,
    SharpMeasureVariance.variance_diracMixture hq0 hq1]

/-- A two-point law with distinct endpoints and both weights positive has
strictly positive variance. -/
theorem variance_diracMixture_pos {m M q : ℝ} (hM : m < M)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < SharpMeasureVariance.variance (SharpMeasure.diracMixture m M q) := by
  rw [SharpMeasureVariance.variance_diracMixture hq0.le hq1.le]
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hM' : 0 < M - m := sub_pos.mpr hM
  positivity

/-- The exact gap/variance ratio of every nondegenerate two-point law lies
between the two logarithmic curvature constants. -/
theorem logGap_div_variance_diracMixture_bounds {m M q : ℝ}
    (hm : 0 < m) (hM : m < M) (hq0 : 0 < q) (hq1 : q < 1) :
    1 / (2 * M ^ 2) ≤
        SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M q) /
          SharpMeasureVariance.variance (SharpMeasure.diracMixture m M q) ∧
      SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M q) /
          SharpMeasureVariance.variance (SharpMeasure.diracMixture m M q) ≤
        1 / (2 * m ^ 2) := by
  let : IsProbabilityMeasure (SharpMeasure.diracMixture m M q) :=
    SharpMeasure.isProbabilityMeasure_diracMixture hq0.le hq1.le
  have h := SharpMeasureVariance.integral_log_gap_variance_bounds_of_ae
    (μ := SharpMeasure.diracMixture m M q) hm hM
    (SharpMeasure.ae_diracMixture_mem_Icc hM)
  have hv := variance_diracMixture_pos hM hq0 hq1
  constructor
  · apply (le_div_iff₀ hv).2
    convert h.1 using 1
    ring
  · apply (div_le_iff₀ hv).2
    convert h.2 using 1
    ring

/-- As the upper endpoint decreases to `m`, the equal-weight two-point
Gap/variance ratio converges to `1 / (2 * m ^ 2)`. -/
theorem tendsto_logGap_div_variance_equalDiracMixture_upper {m : ℝ} (hm : 0 < m) :
    Tendsto
      (fun M : ℝ =>
        SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) /
          SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)))
      (𝓝[>] m) (𝓝 (1 / (2 * m ^ 2))) := by
  have hMlim : Tendsto (fun M : ℝ => M) (𝓝[>] m) (𝓝 m) := by
    change Tendsto id (𝓝[>] m) (𝓝 m)
    exact (continuousAt_id (x := m)).tendsto.mono_left
      (nhdsWithin_le_nhds (a := m) (s := Set.Ioi m))
  have hden : Tendsto (fun M : ℝ => 2 * M ^ 2) (𝓝[>] m) (𝓝 (2 * m ^ 2)) :=
    Filter.Tendsto.const_mul 2 (hMlim.pow 2)
  have hlower : Tendsto (fun M : ℝ => 1 / (2 * M ^ 2))
      (𝓝[>] m) (𝓝 (1 / (2 * m ^ 2))) :=
    tendsto_const_nhds.div hden (by positivity)
  have hupper : Tendsto (fun _ : ℝ => 1 / (2 * m ^ 2))
      (𝓝[>] m) (𝓝 (1 / (2 * m ^ 2))) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [self_mem_nhdsWithin (a := m) (s := Set.Ioi m)] with M hM
    change m < M at hM
    exact (logGap_div_variance_diracMixture_bounds hm hM
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).1
  · filter_upwards [self_mem_nhdsWithin (a := m) (s := Set.Ioi m)] with M hM
    change m < M at hM
    exact (logGap_div_variance_diracMixture_bounds hm hM
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).2

/-- As the lower endpoint increases to `M`, the equal-weight two-point
Gap/variance ratio converges to `1 / (2 * M ^ 2)`. -/
theorem tendsto_logGap_div_variance_equalDiracMixture_lower {M : ℝ} (hM : 0 < M) :
    Tendsto
      (fun m : ℝ =>
        SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) /
          SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)))
      (𝓝[<] M) (𝓝 (1 / (2 * M ^ 2))) := by
  have hmlim : Tendsto (fun m : ℝ => m) (𝓝[<] M) (𝓝 M) := by
    change Tendsto id (𝓝[<] M) (𝓝 M)
    exact (continuousAt_id (x := M)).tendsto.mono_left
      (nhdsWithin_le_nhds (a := M) (s := Set.Iio M))
  have hden : Tendsto (fun m : ℝ => 2 * m ^ 2) (𝓝[<] M) (𝓝 (2 * M ^ 2)) :=
    Filter.Tendsto.const_mul 2 (hmlim.pow 2)
  have hupper : Tendsto (fun m : ℝ => 1 / (2 * m ^ 2))
      (𝓝[<] M) (𝓝 (1 / (2 * M ^ 2))) :=
    tendsto_const_nhds.div hden (by positivity)
  have hlower : Tendsto (fun _ : ℝ => 1 / (2 * M ^ 2))
      (𝓝[<] M) (𝓝 (1 / (2 * M ^ 2))) := tendsto_const_nhds
  have hpos : ∀ᶠ m : ℝ in 𝓝[<] M, 0 < m :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hM)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [self_mem_nhdsWithin (a := M) (s := Set.Iio M), hpos] with m hmM hm
    change m < M at hmM
    exact (logGap_div_variance_diracMixture_bounds hm hmM
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).1
  · filter_upwards [self_mem_nhdsWithin (a := M) (s := Set.Iio M), hpos] with m hmM hm
    change m < M at hmM
    exact (logGap_div_variance_diracMixture_bounds hm hmM
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).2

/-- No multiplier strictly below `1 / (2 * m ^ 2)` can upper-bound the
logarithmic gap by that multiplier times the variance uniformly on `[m, M]`.
The witness is an equal-weight two-point law with positive variance. -/
theorem exists_upper_variance_constant_counterexample {m K : ℝ} (hm : 0 < m)
    (hK : K < 1 / (2 * m ^ 2)) :
    ∃ M : ℝ, m < M ∧
      K * SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)) <
        SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) := by
  have hev : ∀ᶠ M : ℝ in 𝓝[>] m,
      K < SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) /
        SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)) :=
    (tendsto_logGap_div_variance_equalDiracMixture_upper hm).eventually
      (Ioi_mem_nhds hK)
  obtain ⟨M, hKM, hmM⟩ :=
    (hev.and (self_mem_nhdsWithin (a := m) (s := Set.Ioi m))).exists
  change m < M at hmM
  refine ⟨M, hmM, ?_⟩
  exact (lt_div_iff₀ (variance_diracMixture_pos hmM
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))).mp hKM

/-- No multiplier strictly above `1 / (2 * M ^ 2)` can lower-bound the
logarithmic gap by that multiplier times the variance uniformly on `[m, M]`.
The witness is an equal-weight two-point law with positive variance. -/
theorem exists_lower_variance_constant_counterexample {M K : ℝ} (hM : 0 < M)
    (hK : 1 / (2 * M ^ 2) < K) :
    ∃ m : ℝ, 0 < m ∧ m < M ∧
      SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) <
        K * SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)) := by
  have hev : ∀ᶠ m : ℝ in 𝓝[<] M,
      SharpMeasureVariance.logGap (SharpMeasure.diracMixture m M (1 / 2)) /
          SharpMeasureVariance.variance (SharpMeasure.diracMixture m M (1 / 2)) < K :=
    (tendsto_logGap_div_variance_equalDiracMixture_lower hM).eventually
      (Iio_mem_nhds hK)
  have hpos : ∀ᶠ m : ℝ in 𝓝[<] M, 0 < m :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hM)
  obtain ⟨m, ⟨hratio, hmM⟩, hm⟩ :=
    ((hev.and (self_mem_nhdsWithin (a := M) (s := Set.Iio M))).and hpos).exists
  change m < M at hmM
  refine ⟨m, hm, hmM, ?_⟩
  exact (div_lt_iff₀ (variance_diracMixture_pos hmM
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))).mp hratio

end SafeAgents.SharpCurvature

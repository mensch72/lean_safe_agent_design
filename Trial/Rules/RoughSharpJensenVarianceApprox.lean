import Trial.Rules.RoughSharpJensenApproximation
import Trial.Rules.RoughSharpJensenArbitraryMeasure
import Trial.Rules.RoughSharpJensenVariance

/-!
# Variance bounds by finite simple-function approximation

This file extends the simple-function approximation in
`RoughSharpJensenApproximation` to centered second moments.  Each approximant is
treated as a finitely supported law on its range, with fiber masses as weights;
the existing finite variance theorem then applies before passing to the limit.
-/

namespace SafeAgents.SharpMeasureVarianceApprox

open MeasureTheory Set Filter TopologicalSpace SafeAgents
open scoped Topology ENNReal BigOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- The finitely supported law of a real simple function, with fiber masses as weights. -/
noncomputable def fiberLaw (f : SimpleFunc α ℝ) : Meas ℝ ℝ :=
  Finsupp.onFinset f.range (fun y => μ.real (f ⁻¹' {y})) (by
    intro y hy
    by_contra hyr
    have hempty : f ⁻¹' {y} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hxy
      apply hyr
      rw [SimpleFunc.mem_range]
      exact ⟨x, hxy⟩
    rw [hempty] at hy
    simp at hy)

@[simp] theorem fiberLaw_apply (f : SimpleFunc α ℝ) (y : ℝ) :
    fiberLaw (μ := μ) f y = μ.real (f ⁻¹' {y}) := by
  classical
  rw [fiberLaw, Finsupp.onFinset_apply]

/-- Expectation under the fiber law is the weighted sum over the simple function's range. -/
theorem expect_fiberLaw (f : SimpleFunc α ℝ) (g : ℝ → ℝ) :
    Meas.expect (fiberLaw (μ := μ) f) g =
      ∑ y ∈ f.range, μ.real (f ⁻¹' {y}) * g y := by
  classical
  unfold Meas.expect fiberLaw
  rw [Finsupp.sum_onFinset]
  · simp only [smul_eq_mul]
  · intro i _
    simp

/-- The fiber law of a simple function under a probability measure is a probability law. -/
theorem fiberLaw_isProb (f : SimpleFunc α ℝ) : Meas.IsProb (fiberLaw (μ := μ) f) := by
  constructor
  · intro y
    rw [fiberLaw_apply]
    exact measureReal_nonneg
  · rw [Meas.mass_eq_expect, expect_fiberLaw]
    simpa using (SharpMeasureApprox.sum_measureReal_range (μ := μ) f)

/-- The mean integral of a simple function is the mean of its fiber law. -/
theorem integral_id_eq_expect_fiberLaw (f : SimpleFunc α ℝ) :
    (∫ x, f x ∂μ) = Meas.expect (fiberLaw (μ := μ) f) id := by
  rw [SharpMeasureApprox.integral_simpleFunc_eq_sum (μ := μ) f, expect_fiberLaw]
  simp only [id_eq]

/-- The logarithmic integral of a simple function is the expectation under its fiber law. -/
theorem integral_log_eq_expect_fiberLaw (f : SimpleFunc α ℝ) :
    (∫ x, Real.log (f x) ∂μ) =
      Meas.expect (fiberLaw (μ := μ) f) (fun y => Real.log y) := by
  rw [SharpMeasureApprox.integral_log_simpleFunc_eq_sum (μ := μ) f, expect_fiberLaw]

/-- The second-moment integral of a simple function is the expectation under its fiber law. -/
theorem integral_sq_eq_expect_fiberLaw (f : SimpleFunc α ℝ) :
    (∫ x, (f x) ^ 2 ∂μ) =
      Meas.expect (fiberLaw (μ := μ) f) (fun y => y ^ 2) := by
  have h := f.map_integral (μ := μ) (fun y : ℝ => y ^ 2)
    f.integrable_of_isFiniteMeasure (by simp)
  rw [(f.map (fun y : ℝ => y ^ 2)).integral_eq_integral (μ := μ)
    (f.map (fun y : ℝ => y ^ 2)).integrable_of_isFiniteMeasure] at h
  rw [expect_fiberLaw]
  simpa only [SimpleFunc.coe_map, Function.comp_apply, smul_eq_mul] using h

/-- Centered second moment as second moment minus squared mean, for any probability measure. -/
theorem integral_centered_sq_eq_integral_sq_sub_sq_integral
    (f : α → ℝ) (hf : Integrable f μ) (hsq : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) =
      (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  let A := ∫ x, f x ∂μ
  have hlin : Integrable (fun x => 2 * A * f x) μ := hf.const_mul (2 * A)
  have hconst : Integrable (fun _ : α => A ^ 2) μ := integrable_const _
  have heq : (fun x => (f x - A) ^ 2) =
      (fun x => (f x) ^ 2 - 2 * A * f x + A ^ 2) := by
    funext x
    ring
  change (∫ x, (f x - A) ^ 2 ∂μ) = (∫ x, (f x) ^ 2 ∂μ) - A ^ 2
  have hsub : Integrable (fun x => (f x) ^ 2 - 2 * A * f x) μ := hsq.sub hlin
  rw [heq, integral_add hsub hconst, integral_sub hsq hlin,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  dsimp [A]
  ring

/-- The variance of a simple function's fiber law is its integral second moment minus
its squared integral mean. -/
theorem variance_fiberLaw_eq (f : SimpleFunc α ℝ) :
    SharpStability.variance (fiberLaw (μ := μ) f) id =
      (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  have h := SharpStability.expect_sq_sub_center
    (fiberLaw_isProb (μ := μ) f) id 0
  have hleft : Meas.expect (fiberLaw (μ := μ) f) (fun y => (id y - 0) ^ 2) =
      ∫ x, (f x) ^ 2 ∂μ := by
    simp only [id_eq, sub_zero]
    exact (integral_sq_eq_expect_fiberLaw (μ := μ) f).symm
  have hmean : Meas.expect (fiberLaw (μ := μ) f) id = ∫ x, f x ∂μ :=
    (integral_id_eq_expect_fiberLaw (μ := μ) f).symm
  rw [hleft, hmean] at h
  simp only [sub_zero] at h
  linarith

variable {m M : ℝ}

/-- The existing finite-support variance bounds for a simple function, expressed using
Bochner integrals and its second moment minus squared mean. -/
theorem simpleFunc_variance_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (f : SimpleFunc ℝ ℝ) (hm : 0 < m) (hM : m < M)
    (hf : ∀ x, f x ∈ Set.Icc m M) :
    ((∫ x, (f x) ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * M ^ 2) ≤
        Real.log (∫ x, f x ∂ν) - ∫ x, Real.log (f x) ∂ν ∧
      Real.log (∫ x, f x ∂ν) - (∫ x, Real.log (f x) ∂ν) ≤
        ((∫ x, (f x) ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * m ^ 2) := by
  have hlaw : Meas.IsProb (fiberLaw (μ := ν) f) := fiberLaw_isProb f
  have hsupport : ∀ y ∈ (fiberLaw (μ := ν) f).support, m ≤ id y ∧ id y ≤ M := by
    intro y hy
    have hyr : y ∈ f.range := Finsupp.support_onFinset_subset hy
    rw [SimpleFunc.mem_range] at hyr
    obtain ⟨x, rfl⟩ := hyr
    exact hf x
  have h := SharpVariance.expect_log_gap_variance_bounds
    (law := fiberLaw (μ := ν) f) (X := id) hlaw hm hM hsupport
  have hvar := variance_fiberLaw_eq (μ := ν) f
  have hmean : Meas.expect (fiberLaw (μ := ν) f) id = ∫ x, f x ∂ν :=
    (integral_id_eq_expect_fiberLaw (μ := ν) f).symm
  have hlog : Meas.expect (fiberLaw (μ := ν) f) (fun y => Real.log (id y)) =
      ∫ x, Real.log (f x) ∂ν := by
    simpa only [id_eq] using (integral_log_eq_expect_fiberLaw (μ := ν) f).symm
  dsimp only [SharpStability.logGap] at h
  rw [hvar, hmean, hlog] at h
  exact h

/-! ### Second-moment approximation and the arbitrary-measure bounds -/

section SecondMomentLimit

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Dominated convergence for the second moments of constrained simple approximants. -/
theorem tendsto_integral_simpleFunc_sq (f : ℕ → SimpleFunc ℝ ℝ) (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) (hf : ∀ n x, f n x ∈ Set.Icc m M)
    (hlim : ∀ x ∈ Set.Icc m M, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ x, (f n x) ^ 2 ∂ν) atTop (𝓝 (∫ x, x ^ 2 ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => (f n x) ^ 2) (f := fun x => x ^ 2)
    (fun _ => M ^ 2) ?_ (integrable_const _) ?_ ?_
  · intro n
    have h := ((f n).map (fun y : ℝ => y ^ 2)).measurable.aestronglyMeasurable (μ := ν)
    simpa only [SimpleFunc.coe_map, Function.comp_def] using h
  · intro n
    filter_upwards [] with x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (SharpMeasureApprox.norm_le_of_mem_Icc hm (hf n x)) 2
  · filter_upwards [hν] with x hx
    exact (hlim x hx).pow 2

/-- Second moments of the standard interval approximants converge to the second moment
of the identity. -/
theorem tendsto_integral_intervalApprox_sq (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto (fun n => ∫ x, (SharpMeasureApprox.intervalApprox m M hM n x) ^ 2 ∂ν) atTop
      (𝓝 (∫ x, x ^ 2 ∂ν)) :=
  tendsto_integral_simpleFunc_sq (ν := ν) (SharpMeasureApprox.intervalApprox m M hM) hm hν
    (SharpMeasureApprox.intervalApprox_mem hM) (fun _ hx => SharpMeasureApprox.tendsto_intervalApprox hM hx)

/-- The approximants' second moments minus squared means converge to the corresponding
limiting expression. -/
theorem tendsto_secondMoment_sub_sq_integral_intervalApprox (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto
      (fun n => (∫ x, (SharpMeasureApprox.intervalApprox m M hM n x) ^ 2 ∂ν) -
        (∫ x, SharpMeasureApprox.intervalApprox m M hM n x ∂ν) ^ 2) atTop
      (𝓝 ((∫ x, x ^ 2 ∂ν) - (∫ x, x ∂ν) ^ 2)) := by
  exact (tendsto_integral_intervalApprox_sq (ν := ν) hm hM hν).sub
    ((SharpMeasureApprox.tendsto_integral_intervalApprox_id (ν := ν) hm hM hν).pow 2)

/-- Bounded positive support makes the second moment integrable. -/
theorem integrable_sq_of_ae_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) : Integrable (fun x : ℝ => x ^ 2) ν := by
  apply Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (M ^ 2)
  filter_upwards [hν] with x hx
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (SharpMeasureApprox.norm_le_of_mem_Icc hm hx) 2

/-- Bounded positive support also makes the centered second moment integrable. -/
theorem integrable_centered_sq_of_ae_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Integrable (fun x : ℝ => (x - ∫ y, y ∂ν) ^ 2) ν := by
  have hid : Integrable (fun x : ℝ => x) ν := by
    exact SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hν
  have hsq : Integrable (fun x : ℝ => x ^ 2) ν :=
    integrable_sq_of_ae_mem_Icc (ν := ν) hm hν
  let A := ∫ x, x ∂ν
  change Integrable (fun x : ℝ => (x - A) ^ 2) ν
  have hlin : Integrable (fun x : ℝ => 2 * A * x) ν := hid.const_mul (2 * A)
  have hsub : Integrable (fun x : ℝ => x ^ 2 - 2 * A * x) ν := hsq.sub hlin
  have hadd : Integrable (fun x : ℝ => x ^ 2 - 2 * A * x + A ^ 2) ν :=
    hsub.add (integrable_const (A ^ 2))
  apply hadd.congr
  filter_upwards [] with x
  ring

/-- The centered second moment of the identity equals second moment minus squared mean. -/
theorem integral_centered_sq_id_of_ae_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    (∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) =
      (∫ x, x ^ 2 ∂ν) - (∫ x, x ∂ν) ^ 2 := by
  have hid : Integrable (fun x : ℝ => x) ν := by
    exact SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hν
  exact integral_centered_sq_eq_integral_sq_sub_sq_integral (μ := ν) (fun x : ℝ => x)
    hid (integrable_sq_of_ae_mem_Icc (ν := ν) hm hν)

/-- The centered second moment is nonnegative for every probability measure. -/
theorem integral_variance_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    0 ≤ ∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν :=
  integral_nonneg (fun x => sq_nonneg _)

/-- **Unconditional variance bounds for an arbitrary probability measure**, proved by
finite simple-function approximation rather than by averaging the quadratic supports. -/
theorem integral_log_gap_variance_bounds_of_ae_mem_Icc (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    (∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) / (2 * M ^ 2) ≤
        Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ∧
      Real.log (∫ x, x ∂ν) - (∫ x, Real.log x ∂ν) ≤
        (∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) / (2 * m ^ 2) := by
  have hgap := SharpMeasureApprox.tendsto_log_gap_intervalApprox (ν := ν) hm hM hν
  have hvar := tendsto_secondMoment_sub_sq_integral_intervalApprox (ν := ν) hm hM hν
  have hlower := le_of_tendsto_of_tendsto' (hvar.div_const (2 * M ^ 2)) hgap (fun n =>
    (simpleFunc_variance_bounds (ν := ν) (SharpMeasureApprox.intervalApprox m M hM n) hm hM
      (SharpMeasureApprox.intervalApprox_mem hM n)).1)
  have hupper := le_of_tendsto_of_tendsto' hgap (hvar.div_const (2 * m ^ 2)) (fun n =>
    (simpleFunc_variance_bounds (ν := ν) (SharpMeasureApprox.intervalApprox m M hM n) hm hM
      (SharpMeasureApprox.intervalApprox_mem hM n)).2)
  have hcenter := integral_centered_sq_id_of_ae_mem_Icc (ν := ν) hm hν
  rw [← hcenter] at hlower hupper
  exact ⟨hlower, hupper⟩

/-- Variance bounds with mass one on `[m,M]` as the support hypothesis. -/
theorem integral_log_gap_variance_bounds_of_measure_Icc_eq_one (hm : 0 < m) (hM : m < M)
    (hν : ν (Set.Icc m M) = 1) :
    (∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) / (2 * M ^ 2) ≤
        Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ∧
      Real.log (∫ x, x ∂ν) - (∫ x, Real.log x ∂ν) ≤
        (∫ x, (x - ∫ y, y ∂ν) ^ 2 ∂ν) / (2 * m ^ 2) :=
  integral_log_gap_variance_bounds_of_ae_mem_Icc hm hM
    (SharpMeasureApprox.ae_mem_Icc_of_measure_eq_one hν)

end SecondMomentLimit

end SafeAgents.SharpMeasureVarianceApprox

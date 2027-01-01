import Trial.Rules.RoughSharpJensenFixedMean
import Trial.Rules.RoughSharpJensenMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sharp logarithmic Jensen bounds by simple-function approximation

This file proves the arbitrary-probability-measure bounds by approximating the
identity by simple functions with values in `[m,M]`.  Each approximant is
handled by the finite weighted-sum theorem on main; dominated convergence then
passes to the limit.  No chord integral is used in the limiting argument.
-/

namespace SafeAgents.SharpMeasureApprox

open MeasureTheory Set Filter TopologicalSpace SafeAgents
open scoped Topology ENNReal BigOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- The Bochner integral of a real simple function as a sum over its range. -/
theorem integral_simpleFunc_eq_sum (f : SimpleFunc α ℝ) :
    ∫ x, f x ∂μ = ∑ y ∈ f.range, μ.real (f ⁻¹' {y}) * y := by
  rw [f.integral_eq_sum f.integrable_of_isFiniteMeasure]
  simp only [smul_eq_mul]

/-- The integral of `log ∘ f` for a real simple function `f`, using the same
fiber weights as the integral of `f`. -/
theorem integral_log_simpleFunc_eq_sum (f : SimpleFunc α ℝ) :
    ∫ x, Real.log (f x) ∂μ =
      ∑ y ∈ f.range, μ.real (f ⁻¹' {y}) * Real.log y := by
  have h := f.map_integral (μ := μ) Real.log f.integrable_of_isFiniteMeasure Real.log_zero
  rw [(f.map Real.log).integral_eq_integral (μ := μ)
    (f.map Real.log).integrable_of_isFiniteMeasure] at h
  simpa only [SimpleFunc.coe_map, Function.comp_apply, smul_eq_mul] using h

/-- The fiber weights of a simple function under a probability measure sum to one. -/
theorem sum_measureReal_range (f : SimpleFunc α ℝ) :
    ∑ y ∈ f.range, μ.real (f ⁻¹' {y}) = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := μ) f.range (f := f)
    (fun y _ => f.measurableSet_fiber y)
  rw [SimpleFunc.coe_range, Set.preimage_range] at h
  simpa [measureReal_def] using h

variable {m M : ℝ}

/-- The universal sharp bound for a simple function taking values in `[m,M]`. -/
theorem simpleFunc_log_gap_le_optimal (f : SimpleFunc α ℝ)
    (hm : 0 < m) (hM : m < M) (hf : ∀ x, f x ∈ Set.Icc m M) :
    Real.log (∫ x, f x ∂μ) - ∫ x, Real.log (f x) ∂μ ≤
      SharpTwoPoint.optimalLogGap m M := by
  rw [integral_simpleFunc_eq_sum, integral_log_simpleFunc_eq_sum]
  refine SharpFixedMean.finset_log_gap_le_optimal_via_chord f.range
    (fun y => μ.real (f ⁻¹' {y})) (fun y => y) (fun y _ => measureReal_nonneg)
    (sum_measureReal_range f) hm hM ?_
  intro y hy
  rw [SimpleFunc.mem_range] at hy
  obtain ⟨x, rfl⟩ := hy
  exact hf x

/-- The fixed-mean chord bound for a simple function taking values in `[m,M]`. -/
theorem simpleFunc_log_gap_le_chord (f : SimpleFunc α ℝ)
    (hm : 0 < m) (hM : m < M) (hf : ∀ x, f x ∈ Set.Icc m M) :
    Real.log (∫ x, f x ∂μ) - ∫ x, Real.log (f x) ∂μ ≤
      Real.log (∫ x, f x ∂μ) - SharpUniversal.logChord m M (∫ x, f x ∂μ) := by
  rw [integral_simpleFunc_eq_sum, integral_log_simpleFunc_eq_sum]
  refine SharpFixedMean.finset_log_gap_le_chord f.range
    (fun y => μ.real (f ⁻¹' {y})) (fun y => y) (fun y _ => measureReal_nonneg)
    (sum_measureReal_range f) hm hM ?_
  intro y hy
  rw [SimpleFunc.mem_range] at hy
  obtain ⟨x, rfl⟩ := hy
  exact hf x

/-! ### Bounded-support integrability and means -/

section BoundedSupport

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {m M : ℝ}

theorem norm_le_of_mem_Icc {x : ℝ} (hm : 0 < m) (hx : x ∈ Set.Icc m M) :
    ‖x‖ ≤ M := by
  rw [Real.norm_of_nonneg (hm.trans_le hx.1).le]
  exact hx.2

theorem norm_log_le_of_mem_Icc {x : ℝ} (hm : 0 < m) (hx : x ∈ Set.Icc m M) :
    ‖Real.log x‖ ≤ |Real.log m| + |Real.log M| := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hlo := Real.log_le_log hm hx.1
    linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
  · have hhi := Real.log_le_log (hm.trans_le hx.1) hx.2
    linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]

/-- Bounded support makes the identity integrable. -/
theorem integrable_id_of_ae_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) : Integrable id ν := by
  apply Integrable.of_bound measurable_id.aestronglyMeasurable M
  filter_upwards [hν] with x hx
  exact norm_le_of_mem_Icc hm hx

/-- Bounded positive support makes the natural logarithm integrable. -/
theorem integrable_log_of_ae_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) : Integrable Real.log ν := by
  apply Integrable.of_bound Real.measurable_log.aestronglyMeasurable
    (|Real.log m| + |Real.log M|)
  filter_upwards [hν] with x hx
  exact norm_log_le_of_mem_Icc hm hx

/-- The mean of a probability measure supported in `[m,M]` lies in that interval. -/
theorem integral_id_mem_Icc (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) : (∫ x, x ∂ν) ∈ Set.Icc m M := by
  have hid := integrable_id_of_ae_mem_Icc (ν := ν) hm hν
  constructor
  · have h := integral_mono_ae (integrable_const (μ := ν) m) hid
      (hν.mono fun x hx => hx.1)
    simpa using h
  · have h := integral_mono_ae hid (integrable_const (μ := ν) M)
      (hν.mono fun x hx => hx.2)
    simpa using h

/-- Mass one on `[m,M]` is equivalent to the almost-everywhere support formulation. -/
theorem ae_mem_Icc_of_measure_eq_one (hν : ν (Set.Icc m M) = 1) :
    ∀ᵐ x ∂ν, x ∈ Set.Icc m M :=
  (mem_ae_iff_prob_eq_one (μ := ν) (s := Set.Icc m M) measurableSet_Icc).2 hν

end BoundedSupport

/-! ### Simple-function approximation of the identity -/

section ApproximationLimit

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {m M : ℝ}

/-- The standard simple-function approximants of `id`, with all values constrained
to `[m,M]`. -/
noncomputable def intervalApprox (m M : ℝ) (hM : m < M) (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id (Set.Icc m M) m ⟨le_rfl, hM.le⟩ n

theorem intervalApprox_mem (hM : m < M) (n : ℕ) (x : ℝ) :
    intervalApprox m M hM n x ∈ Set.Icc m M := by
  simpa only [intervalApprox] using
    (SimpleFunc.approxOn_mem (f := id) measurable_id (s := Set.Icc m M) (y₀ := m)
      ⟨le_rfl, hM.le⟩ n x)

theorem tendsto_intervalApprox (hM : m < M) {x : ℝ} (hx : x ∈ Set.Icc m M) :
    Tendsto (fun n => intervalApprox m M hM n x) atTop (𝓝 x) := by
  have hxcl : id x ∈ closure (Set.Icc m M) := by
    simpa only [id_eq] using subset_closure hx
  simpa only [intervalApprox, id_eq] using
    (SimpleFunc.tendsto_approxOn (f := id) measurable_id (s := Set.Icc m M) (y₀ := m)
      ⟨le_rfl, hM.le⟩ (x := x) hxcl)

/-- Dominated convergence for simple approximants of the identity. -/
theorem tendsto_integral_simpleFunc_id (f : ℕ → SimpleFunc ℝ ℝ) (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) (hf : ∀ n x, f n x ∈ Set.Icc m M)
    (hlim : ∀ x ∈ Set.Icc m M, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 (∫ x, x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => f n x) (f := id) (fun _ => M) ?_ (integrable_const M) ?_ ?_
  · intro n
    exact (f n).measurable.aestronglyMeasurable
  · intro n
    filter_upwards [] with x
    exact norm_le_of_mem_Icc hm (hf n x)
  · filter_upwards [hν] with x hx
    exact hlim x hx

/-- Dominated convergence for the logarithms of simple approximants. -/
theorem tendsto_integral_simpleFunc_log (f : ℕ → SimpleFunc ℝ ℝ) (hm : 0 < m)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) (hf : ∀ n x, f n x ∈ Set.Icc m M)
    (hlim : ∀ x ∈ Set.Icc m M, Tendsto (fun n => f n x) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ x, Real.log (f n x) ∂ν) atTop
      (𝓝 (∫ x, Real.log x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => Real.log (f n x)) (f := Real.log)
    (fun _ => |Real.log m| + |Real.log M|) ?_ (integrable_const _) ?_ ?_
  · intro n
    have h := ((f n).map Real.log).measurable.aestronglyMeasurable (μ := ν)
    simpa only [SimpleFunc.coe_map, Function.comp_def] using h
  · intro n
    filter_upwards [] with x
    exact norm_log_le_of_mem_Icc hm (hf n x)
  · filter_upwards [hν] with x hx
    exact (hlim x hx).log (ne_of_gt (hm.trans_le hx.1))

end ApproximationLimit

/-! ### Passage to the limit -/

section MainResults

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {m M : ℝ}

theorem tendsto_integral_intervalApprox_id (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto (fun n => ∫ x, intervalApprox m M hM n x ∂ν) atTop
      (𝓝 (∫ x, x ∂ν)) :=
  tendsto_integral_simpleFunc_id (intervalApprox m M hM) hm hν
    (intervalApprox_mem hM) (fun _ hx => tendsto_intervalApprox hM hx)

theorem tendsto_integral_intervalApprox_log (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto (fun n => ∫ x, Real.log (intervalApprox m M hM n x) ∂ν) atTop
      (𝓝 (∫ x, Real.log x ∂ν)) :=
  tendsto_integral_simpleFunc_log (intervalApprox m M hM) hm hν
    (intervalApprox_mem hM) (fun _ hx => tendsto_intervalApprox hM hx)

theorem tendsto_log_gap_intervalApprox (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto
      (fun n => Real.log (∫ x, intervalApprox m M hM n x ∂ν) -
        ∫ x, Real.log (intervalApprox m M hM n x) ∂ν) atTop
      (𝓝 (Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν)) := by
  have hmean := tendsto_integral_intervalApprox_id (ν := ν) hm hM hν
  have hlog := tendsto_integral_intervalApprox_log (ν := ν) hm hM hν
  have hmean_mem := integral_id_mem_Icc (ν := ν) hm hν
  exact (hmean.log (ne_of_gt (hm.trans_le hmean_mem.1))).sub hlog

theorem continuous_logChord (m M : ℝ) : Continuous (SharpUniversal.logChord m M) := by
  unfold SharpUniversal.logChord
  fun_prop

theorem tendsto_log_sub_logChord_intervalApprox (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Tendsto
      (fun n => Real.log (∫ x, intervalApprox m M hM n x ∂ν) -
        SharpUniversal.logChord m M (∫ x, intervalApprox m M hM n x ∂ν)) atTop
      (𝓝 (Real.log (∫ x, x ∂ν) - SharpUniversal.logChord m M (∫ x, x ∂ν))) := by
  have hmean := tendsto_integral_intervalApprox_id (ν := ν) hm hM hν
  have hmean_mem := integral_id_mem_Icc (ν := ν) hm hν
  have hlogmean := hmean.log (ne_of_gt (hm.trans_le hmean_mem.1))
  have hchord := ((continuous_logChord m M).tendsto (∫ x, x ∂ν)).comp hmean
  exact hlogmean.sub hchord

/-- **Universal sharp logarithmic Jensen gap for an arbitrary probability measure.**
The support hypothesis is almost everywhere; integrability is derived from it. -/
theorem integral_log_gap_le_optimal_of_ae_mem_Icc (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ≤
      SharpTwoPoint.optimalLogGap m M := by
  refine le_of_tendsto (tendsto_log_gap_intervalApprox (ν := ν) hm hM hν) ?_
  filter_upwards [] with n
  exact simpleFunc_log_gap_le_optimal (μ := ν) (intervalApprox m M hM n) hm hM
    (intervalApprox_mem hM n)

/-- **Fixed-mean chord bound for an arbitrary probability measure.** -/
theorem integral_log_gap_le_chord_of_ae_mem_Icc (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ≤
      Real.log (∫ x, x ∂ν) - SharpUniversal.logChord m M (∫ x, x ∂ν) := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_log_gap_intervalApprox (ν := ν) hm hM hν)
    (tendsto_log_sub_logChord_intervalApprox (ν := ν) hm hM hν) ?_
  intro n
  exact simpleFunc_log_gap_le_chord (μ := ν) (intervalApprox m M hM n) hm hM
    (intervalApprox_mem hM n)

/-- Universal bound with mass one on `[m,M]` as the support hypothesis. -/
theorem integral_log_gap_le_optimal_of_measure_Icc_eq_one (hm : 0 < m) (hM : m < M)
    (hν : ν (Set.Icc m M) = 1) :
    Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ≤
      SharpTwoPoint.optimalLogGap m M :=
  integral_log_gap_le_optimal_of_ae_mem_Icc hm hM (ae_mem_Icc_of_measure_eq_one hν)

/-- Fixed-mean chord bound with mass one on `[m,M]` as the support hypothesis. -/
theorem integral_log_gap_le_chord_of_measure_Icc_eq_one (hm : 0 < m) (hM : m < M)
    (hν : ν (Set.Icc m M) = 1) :
    Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν ≤
      Real.log (∫ x, x ∂ν) - SharpUniversal.logChord m M (∫ x, x ∂ν) :=
  integral_log_gap_le_chord_of_ae_mem_Icc hm hM (ae_mem_Icc_of_measure_eq_one hν)

/-- Jensen's inequality for a simple function with positive values, proved by the
same finite fiber-weight sum used in the sharp bounds. -/
theorem simpleFunc_integral_log_le_log_integral (f : SimpleFunc ℝ ℝ) (hm : 0 < m)
    (hf : ∀ x, f x ∈ Set.Icc m M) :
    (∫ x, Real.log (f x) ∂ν) ≤ Real.log (∫ x, f x ∂ν) := by
  have hrange : ∀ y ∈ f.range, y ∈ Set.Ioi (0 : ℝ) := by
    intro y hy
    rw [SimpleFunc.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact hm.trans_le (hf x).1
  rw [integral_simpleFunc_eq_sum (μ := ν), integral_log_simpleFunc_eq_sum (μ := ν)]
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := f.range) (w := fun y => ν.real (f ⁻¹' {y})) (p := fun y => y)
    (fun y _ => measureReal_nonneg) (sum_measureReal_range (μ := ν) f)
    (fun y hy => hrange y hy)
  simpa only [smul_eq_mul] using h

/-- **Jensen's inequality for an arbitrary probability measure** with positive
bounded support, obtained as a limit of the finite weighted-sum inequality. -/
theorem integral_log_le_log_integral_id_of_ae_mem_Icc (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    (∫ x, Real.log x ∂ν) ≤ Real.log (∫ x, x ∂ν) := by
  have hlog := tendsto_integral_intervalApprox_log (ν := ν) hm hM hν
  have hmean := tendsto_integral_intervalApprox_id (ν := ν) hm hM hν
  have hmean_mem := integral_id_mem_Icc (ν := ν) hm hν
  have hlogmean := hmean.log (ne_of_gt (hm.trans_le hmean_mem.1))
  refine le_of_tendsto_of_tendsto' hlog hlogmean ?_
  intro n
  exact simpleFunc_integral_log_le_log_integral (ν := ν)
    (intervalApprox m M hM n) hm (intervalApprox_mem hM n)

/-- The arbitrary-measure logarithmic Jensen gap is nonnegative. -/
theorem integral_log_gap_nonneg_of_ae_mem_Icc (hm : 0 < m) (hM : m < M)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    0 ≤ Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν :=
  sub_nonneg.mpr (integral_log_le_log_integral_id_of_ae_mem_Icc hm hM hν)

omit [IsProbabilityMeasure ν] in
/-- Exact conversion of the arbitrary-measure additive-level gap to the natural-log gap. -/
theorem integral_levelI_gap_eq (ζ : ℝ) :
    levelI ζ (∫ x, x ∂ν) - ∫ x, levelI ζ x ∂ν =
      (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν) := by
  simp only [Meas.levelI_eq_log_mul]
  rw [integral_const_mul]
  ring

/-- Positive-`ζ` universal sharp additive-level bound for an arbitrary probability measure. -/
theorem integral_levelI_gap_le_optimal_of_ae_mem_Icc {ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    levelI ζ (∫ x, x ∂ν) - ∫ x, levelI ζ x ∂ν ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [integral_levelI_gap_eq]
  have hgap := integral_log_gap_le_optimal_of_ae_mem_Icc (ν := ν) hm hM hν
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν) ≤
        (1 / ζ / Real.log 2) * SharpTwoPoint.optimalLogGap m M :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by ring

/-- Positive-`ζ` fixed-mean additive-level chord bound for an arbitrary probability measure. -/
theorem integral_levelI_gap_le_chord_of_ae_mem_Icc {ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc m M) :
    levelI ζ (∫ x, x ∂ν) - ∫ x, levelI ζ x ∂ν ≤
      (1 / ζ) * (Real.log (∫ x, x ∂ν) -
        SharpUniversal.logChord m M (∫ x, x ∂ν)) / Real.log 2 := by
  rw [integral_levelI_gap_eq]
  have hgap := integral_log_gap_le_chord_of_ae_mem_Icc (ν := ν) hm hM hν
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂ν) - ∫ x, Real.log x ∂ν) ≤
        (1 / ζ / Real.log 2) * (Real.log (∫ x, x ∂ν) -
          SharpUniversal.logChord m M (∫ x, x ∂ν)) :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * (Real.log (∫ x, x ∂ν) -
          SharpUniversal.logChord m M (∫ x, x ∂ν)) / Real.log 2 := by ring

end MainResults


end SafeAgents.SharpMeasureApprox

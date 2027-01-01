import Trial.Rules.RoughSharpJensenFixedMean
import Trial.Rules.RoughSharpJensenMeasure

/-!
# Sharp logarithmic Jensen bounds for arbitrary probability measures on `ℝ`

The proofs average the secant-chord inequality directly.  In particular, no
finite-support or discreteness assumption is needed.  The two integrability
hypotheses can either be supplied explicitly or derived from an almost-everywhere
bound on `[m,M]` using `integrable_id_of_ae_mem_Icc` and
`integrable_log_of_ae_mem_Icc`.
-/

namespace SafeAgents.SharpMeasure

open MeasureTheory Set
open SafeAgents.SharpUniversal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A probability measure assigning mass one to a measurable set is supported there a.e. -/
theorem ae_mem_of_measure_eq_one {s : Set ℝ} (hs : MeasurableSet s) (hμ : μ s = 1) :
    ∀ᵐ x ∂μ, x ∈ s :=
  (mem_ae_iff_prob_eq_one hs).2 hμ

/-- Bounded almost-everywhere support makes the identity integrable. -/
theorem integrable_id_of_ae_mem_Icc {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) : Integrable (fun x : ℝ => x) μ := by
  apply Integrable.of_bound measurable_id.aestronglyMeasurable (|m| + |M|)
  filter_upwards [hμ] with x hx
  rcases hx with ⟨hxm, hxM⟩
  rw [Real.norm_eq_abs]
  change |x| ≤ |m| + |M|
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le m, abs_nonneg M]
  · linarith [le_abs_self M, abs_nonneg m]

/-- On positive bounded almost-everywhere support, `Real.log` is integrable. -/
theorem integrable_log_of_ae_mem_Icc {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) : Integrable Real.log μ := by
  apply Integrable.of_bound Real.measurable_log.aestronglyMeasurable
    (|Real.log m| + |Real.log M|)
  filter_upwards [hμ] with x hx
  rcases hx with ⟨hxm, hxM⟩
  have hx : 0 < x := hm.trans_le hxm
  have hlo : Real.log m ≤ Real.log x := Real.log_le_log hm hxm
  have hhi : Real.log x ≤ Real.log M := Real.log_le_log hx hxM
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
  · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]

/-- The constant term in the affine form of the logarithmic secant chord. -/
noncomputable def logChordConst (m M : ℝ) : ℝ :=
  (1 + m / (M - m)) * Real.log m - (m / (M - m)) * Real.log M

/-- The slope of the logarithmic secant chord. -/
noncomputable def logChordSlope (m M : ℝ) : ℝ :=
  (Real.log M - Real.log m) / (M - m)

/-- The secant chord is affine, with no nondegeneracy hypothesis needed for this identity. -/
theorem logChord_eq_affine (m M x : ℝ) :
    logChord m M x = logChordConst m M + logChordSlope m M * x := by
  dsimp [logChord, logChordConst, logChordSlope]
  ring

/-- The chord is integrable whenever the identity is integrable. -/
theorem integrable_logChord {m M : ℝ} (hid : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x => logChord m M x) μ := by
  rw [show (fun x => logChord m M x) =
    (fun x => logChordConst m M + logChordSlope m M * x) by
      funext x; exact logChord_eq_affine m M x]
  exact (integrable_const (μ := μ) (logChordConst m M)).add
    (hid.const_mul (logChordSlope m M))

/-- Integration commutes with evaluation of the affine chord at the mean. -/
theorem integral_logChord {m M : ℝ} (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, logChord m M x ∂μ) = logChord m M (∫ x, x ∂μ) := by
  calc
    (∫ x, logChord m M x ∂μ) =
        ∫ x, logChordConst m M + logChordSlope m M * x ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => logChord_eq_affine m M x)
    _ = logChordConst m M + logChordSlope m M * (∫ x, x ∂μ) := by
      rw [integral_add (integrable_const (μ := μ) (logChordConst m M))
        (hid.const_mul (logChordSlope m M)), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
    _ = logChord m M (∫ x, x ∂μ) := (logChord_eq_affine m M _).symm

omit [IsProbabilityMeasure μ] in
/-- The pointwise chord inequality holds almost everywhere under the support hypothesis. -/
theorem ae_logChord_le_log {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (fun x => logChord m M x) ≤ᵐ[μ] Real.log := by
  filter_upwards [hμ] with x hx
  exact logChord_le_log hm hM hx.1 hx.2

/-- The mean lies above the lower endpoint. -/
theorem lower_endpoint_le_integral_id {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hid : Integrable (fun x : ℝ => x) μ) :
    m ≤ ∫ x, x ∂μ := by
  have h := integral_mono_ae (integrable_const (μ := μ) m) hid
    (hμ.mono (fun _ hx => hx.1))
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- The mean lies below the upper endpoint. -/
theorem integral_id_le_upper_endpoint {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, x ∂μ) ≤ M := by
  have h := integral_mono_ae hid (integrable_const (μ := μ) M)
    (hμ.mono (fun _ hx => hx.2))
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- **Fixed-mean chord bound for an arbitrary probability measure on `ℝ`.** -/
theorem integral_log_gap_le_chord {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  have h := integral_mono_ae (integrable_logChord (μ := μ) hid) hlog
    (ae_logChord_le_log hm hM hμ)
  rw [integral_logChord hid] at h
  linarith

/-- **Universal sharp bound for an arbitrary probability measure on `ℝ`.** -/
theorem integral_log_gap_le_optimal {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      SharpTwoPoint.optimalLogGap m M := by
  apply (integral_log_gap_le_chord hm hM hμ hid hlog).trans
  exact SafeAgents.SharpFixedMean.log_sub_logChord_le_optimal hm hM
    (lower_endpoint_le_integral_id hμ hid) (integral_id_le_upper_endpoint hμ hid)

/-- Fixed-mean chord bound with integrability derived from bounded support. -/
theorem integral_log_gap_le_chord_of_ae {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) :=
  integral_log_gap_le_chord hm hM hμ
    (integrable_id_of_ae_mem_Icc hμ) (integrable_log_of_ae_mem_Icc hm hμ)

/-- Universal sharp bound with integrability derived from bounded support. -/
theorem integral_log_gap_le_optimal_of_ae {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      SharpTwoPoint.optimalLogGap m M :=
  integral_log_gap_le_optimal hm hM hμ
    (integrable_id_of_ae_mem_Icc hμ) (integrable_log_of_ae_mem_Icc hm hμ)

/-- Mass-one support in `[m,M]` suffices for the fixed-mean chord bound. -/
theorem integral_log_gap_le_chord_of_Icc_eq_one {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : μ (Set.Icc m M) = 1) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) :=
  integral_log_gap_le_chord_of_ae hm hM
    (ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- Mass-one support in `[m,M]` suffices for the universal sharp bound. -/
theorem integral_log_gap_le_optimal_of_Icc_eq_one {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : μ (Set.Icc m M) = 1) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ≤
      SharpTwoPoint.optimalLogGap m M :=
  integral_log_gap_le_optimal_of_ae hm hM
    (ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- **Jensen's inequality**, obtained independently from Mathlib's concave-integral theorem. -/
theorem integral_log_le_log_integral {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (∫ x, Real.log x ∂μ) ≤ Real.log (∫ x, x ∂μ) := by
  have hsub : Set.Icc m M ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx => hm.trans_le hx.1
  have hconc : ConcaveOn ℝ (Set.Icc m M) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset hsub (convex_Icc m M)
  have hcont : ContinuousOn Real.log (Set.Icc m M) := by
    apply Real.continuousOn_log.mono
    intro x hx
    exact (hm.trans_le hx.1).ne'
  simpa only [Function.comp_apply, id_eq] using
    hconc.le_map_integral hcont isClosed_Icc hμ hid hlog

/-- Integrated chord and logarithm agree exactly when the measure is a.e. supported on
the two endpoints. -/
theorem integral_logChord_eq_integral_log_iff {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (∫ x, logChord m M x ∂μ) = (∫ x, Real.log x ∂μ) ↔
      ∀ᵐ x ∂μ, x = m ∨ x = M := by
  constructor
  · intro heq
    have hae := (integral_eq_iff_of_ae_le (integrable_logChord (μ := μ) hid) hlog
      (ae_logChord_le_log hm hM hμ)).mp heq
    filter_upwards [hμ, hae] with x hx hxy
    by_cases hxm : x = m
    · exact Or.inl hxm
    by_cases hxM : x = M
    · exact Or.inr hxM
    have hint : m < x ∧ x < M := by
      constructor
      · exact lt_of_le_of_ne hx.1 (Ne.symm hxm)
      · exact lt_of_le_of_ne hx.2 hxM
    exact ((SafeAgents.SharpFixedMean.logChord_lt_log_of_interior hm hM hint).ne hxy).elim
  · intro hends
    apply integral_congr_ae
    filter_upwards [hends] with x hx
    rcases hx with hx | hx
    · rw [hx]
      exact SafeAgents.SharpFixedMean.logChord_left m M
    · rw [hx]
      exact SafeAgents.SharpFixedMean.logChord_right hM

/-- **Equality characterization for the arbitrary-measure fixed-mean chord bound.** -/
theorem integral_log_gap_eq_chord_iff {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ =
        Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) ↔
      ∀ᵐ x ∂μ, x = m ∨ x = M := by
  rw [← integral_logChord (μ := μ) hid]
  constructor
  · intro heq
    apply (integral_logChord_eq_integral_log_iff hm hM hμ hid hlog).mp
    linarith
  · intro hends
    have heq := (integral_logChord_eq_integral_log_iff hm hM hμ hid hlog).mpr hends
    linarith

/-- On a.e. endpoint-supported measures, the expected logarithm is the chord at the mean. -/
theorem integral_log_eq_logChord_of_ae_endpoints {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hends : ∀ᵐ x ∂μ, x = m ∨ x = M) :
    (∫ x, Real.log x ∂μ) = logChord m M (∫ x, x ∂μ) := by
  rw [← integral_logChord (μ := μ) hid]
  exact ((integral_logChord_eq_integral_log_iff hm hM hμ hid hlog).mpr hends).symm

/-- The endpoint weight determined by the arbitrary measure's mean. -/
theorem integral_log_eq_weighted_endpoints_of_ae_endpoints {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hends : ∀ᵐ x ∂μ, x = m ∨ x = M) :
    (∫ x, Real.log x ∂μ) =
      (1 - SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ)) * Real.log m +
        SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ) * Real.log M := by
  rw [integral_log_eq_logChord_of_ae_endpoints hm hM hμ hid hlog hends]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The endpoint weight determined by the mean has exactly that mean. -/
theorem weighted_mean_endpointWeight_integral {m M : ℝ} (hM : m < M) :
    (1 - SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ)) * m +
        SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ) * M =
      ∫ x, x ∂μ :=
  SafeAgents.SharpFixedMean.weighted_mean_endpointWeight hM

/-- **Strict chord bound when the interior has positive measure.** -/
theorem integral_log_gap_lt_chord_of_interior {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hint : μ {x | m < x ∧ x < M} ≠ 0) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ <
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  rcases (integral_log_gap_le_chord hm hM hμ hid hlog).eq_or_lt with heq | hlt
  · have hends := (integral_log_gap_eq_chord_iff hm hM hμ hid hlog).mp heq
    have hae : ∀ᵐ x ∂μ, ¬(m < x ∧ x < M) := by
      filter_upwards [hends] with x hx
      rcases hx with hx | hx
      · rw [hx]
        simp
      · rw [hx]
        simp
    have hzero : μ {x | m < x ∧ x < M} = 0 := by
      simpa only [not_not] using (ae_iff.mp hae)
    exact (hint hzero).elim
  · exact hlt

/-- Positive measure of the interior, written with `<` rather than `≠ 0`. -/
theorem integral_log_gap_lt_chord_of_interior_pos {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hint : 0 < μ {x | m < x ∧ x < M}) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ <
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) :=
  integral_log_gap_lt_chord_of_interior hm hM hμ hid hlog hint.ne'

/-- An interior atom also makes the chord bound strict. -/
theorem integral_log_gap_lt_chord_of_interior_atom {m M x₀ : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hx₀ : m < x₀ ∧ x₀ < M) (hatom : μ {x₀} ≠ 0) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ <
      Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) := by
  apply integral_log_gap_lt_chord_of_interior hm hM hμ hid hlog
  intro hzero
  apply hatom
  apply measure_mono_null (s := {x₀}) (t := {x | m < x ∧ x < M}) _ hzero
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact hx₀

/-- Interior mass makes the universal sharp bound strict as well. -/
theorem integral_log_gap_lt_optimal_of_interior {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hint : μ {x | m < x ∧ x < M} ≠ 0) :
    Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ <
      SharpTwoPoint.optimalLogGap m M := by
  apply (integral_log_gap_lt_chord_of_interior hm hM hμ hid hlog hint).trans_le
  exact SafeAgents.SharpFixedMean.log_sub_logChord_le_optimal hm hM
    (lower_endpoint_le_integral_id hμ hid) (integral_id_le_upper_endpoint hμ hid)

/-- The two-point measure with weight `1-q` at `m` and weight `q` at `M`. -/
noncomputable def diracMixture (m M q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac m + ENNReal.ofReal q • Measure.dirac M

/-- A Dirac mixture with weights in `[0,1]` is a probability measure. -/
theorem isProbabilityMeasure_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (diracMixture m M q) :=
  SharpMeasureBridge.isProbabilityMeasure_endpointDiracMeasure hq0 hq1

/-- Integration against a Dirac mixture is the weighted two-term sum. -/
theorem integral_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : ℝ → ℝ) :
    (∫ x, f x ∂diracMixture m M q) = (1 - q) * f m + q * f M :=
  SharpMeasureBridge.integral_endpointDiracMeasure hq0 hq1 f

/-- Both Dirac points lie in `[m,M]`. -/
theorem ae_diracMixture_mem_Icc {m M q : ℝ} (hM : m < M) :
    ∀ᵐ x ∂diracMixture m M q, x ∈ Set.Icc m M :=
  SharpMeasureBridge.ae_endpointDiracMeasure_mem_Icc hM

/-- A Dirac mixture with weights in `[0,1]` assigns mass one to `[m,M]`. -/
theorem diracMixture_Icc_eq_one {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM : m < M) :
    diracMixture m M q (Set.Icc m M) = 1 :=
  SharpMeasureBridge.endpointDiracMeasure_Icc_eq_one hq0 hq1 hM

/-- The identity is integrable against a Dirac probability mixture. -/
theorem integrable_id_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hM : m < M) : Integrable (fun x : ℝ => x) (diracMixture m M q) := by
  let : IsProbabilityMeasure (diracMixture m M q) :=
    isProbabilityMeasure_diracMixture hq0 hq1
  exact integrable_id_of_ae_mem_Icc (ae_diracMixture_mem_Icc hM)

/-- The logarithm is integrable against a positive-endpoint Dirac probability mixture. -/
theorem integrable_log_diracMixture {m M q : ℝ} (hm : 0 < m) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hM : m < M) : Integrable Real.log (diracMixture m M q) := by
  let : IsProbabilityMeasure (diracMixture m M q) :=
    isProbabilityMeasure_diracMixture hq0 hq1
  exact integrable_log_of_ae_mem_Icc hm (ae_diracMixture_mem_Icc hM)

/-- The mean of a Dirac mixture. -/
theorem integral_id_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ x, x ∂diracMixture m M q) = (1 - q) * m + q * M :=
  integral_diracMixture hq0 hq1 (fun x => x)

/-- The expected logarithm of a Dirac mixture. -/
theorem integral_log_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ x, Real.log x ∂diracMixture m M q) =
      (1 - q) * Real.log m + q * Real.log M :=
  integral_diracMixture hq0 hq1 Real.log

/-- The Dirac mixture at the weight prescribed by `a` has mean `a`. -/
theorem integral_id_diracMixture_endpointWeight {m M a : ℝ} (hM : m < M)
    (ha : m ≤ a ∧ a ≤ M) :
    (∫ x, x ∂diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) = a := by
  rw [integral_id_diracMixture
    (SafeAgents.SharpFixedMean.endpointWeight_nonneg hM ha.1)
    (SafeAgents.SharpFixedMean.endpointWeight_le_one hM ha.2)]
  exact SafeAgents.SharpFixedMean.weighted_mean_endpointWeight hM

/-- **Fixed-mean sharpness:** the endpoint Dirac mixture attains the chord bound at `a`. -/
theorem integral_log_gap_diracMixture_endpointWeight {m M a : ℝ} (hM : m < M)
    (ha : m ≤ a ∧ a ≤ M) :
    Real.log (∫ x, x ∂diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) -
        ∫ x, Real.log x ∂diracMixture m M
          (SafeAgents.SharpFixedMean.endpointWeight m M a) =
      Real.log a - logChord m M a := by
  have hq0 := SafeAgents.SharpFixedMean.endpointWeight_nonneg hM ha.1
  have hq1 := SafeAgents.SharpFixedMean.endpointWeight_le_one hM ha.2
  rw [integral_id_diracMixture hq0 hq1, integral_log_diracMixture hq0 hq1,
    SafeAgents.SharpFixedMean.weighted_mean_endpointWeight hM]
  rfl

/-- The prescribed-mean Dirac mixture satisfies every hypothesis of the arbitrary-measure
bound and attains that bound. -/
theorem endpointDiracMixture_attains {m M a : ℝ} (hm : 0 < m) (hM : m < M)
    (ha : m ≤ a ∧ a ≤ M) :
    IsProbabilityMeasure
        (diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) ∧
      diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a) (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x)
        (diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) ∧
      Integrable Real.log
        (diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) ∧
      (∫ x, x ∂diracMixture m M (SafeAgents.SharpFixedMean.endpointWeight m M a)) = a ∧
      Real.log (∫ x, x ∂diracMixture m M
          (SafeAgents.SharpFixedMean.endpointWeight m M a)) -
        ∫ x, Real.log x ∂diracMixture m M
          (SafeAgents.SharpFixedMean.endpointWeight m M a) =
        Real.log a - logChord m M a := by
  have hq0 := SafeAgents.SharpFixedMean.endpointWeight_nonneg hM ha.1
  have hq1 := SafeAgents.SharpFixedMean.endpointWeight_le_one hM ha.2
  exact ⟨isProbabilityMeasure_diracMixture hq0 hq1,
    diracMixture_Icc_eq_one hq0 hq1 hM,
    integrable_id_diracMixture hq0 hq1 hM,
    integrable_log_diracMixture hm hq0 hq1 hM,
    integral_id_diracMixture_endpointWeight hM ha,
    integral_log_gap_diracMixture_endpointWeight hM ha⟩

/-- For an arbitrary measure, the endpoint weight is determined by its integral mean. -/
theorem integral_id_diracMixture_endpointWeight_integral {m M : ℝ} (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, x ∂diracMixture m M
      (SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ))) = ∫ x, x ∂μ :=
  integral_id_diracMixture_endpointWeight hM
    ⟨lower_endpoint_le_integral_id hμ hid, integral_id_le_upper_endpoint hμ hid⟩

/-- For an arbitrary measure, its mean-matched Dirac mixture attains its fixed-mean bound. -/
theorem integral_log_gap_diracMixture_endpointWeight_integral {m M : ℝ} (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hid : Integrable (fun x : ℝ => x) μ) :
    Real.log (∫ x, x ∂diracMixture m M
        (SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ))) -
      ∫ x, Real.log x ∂diracMixture m M
        (SafeAgents.SharpFixedMean.endpointWeight m M (∫ x, x ∂μ)) =
    Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ) :=
  integral_log_gap_diracMixture_endpointWeight hM
    ⟨lower_endpoint_le_integral_id hμ hid, integral_id_le_upper_endpoint hμ hid⟩

/-- The canonical optimal-weight Dirac mixture attains the universal sharp constant. -/
theorem integral_log_gap_diracMixture_optimalWeight {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (∫ x, x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M)) -
        ∫ x, Real.log x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M) =
      SharpTwoPoint.optimalLogGap m M :=
  SharpMeasureBridge.integral_log_gap_endpointDiracMeasure_optimalWeight hm hM

/-- Complete sharpness package for the optimal Dirac mixture, including integrability. -/
theorem optimalDiracMixture_attains {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure (diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      diracMixture m M (SharpTwoPoint.optimalWeight m M) (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x) (diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Integrable Real.log (diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Real.log (∫ x, x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M)) -
          ∫ x, Real.log x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M) =
        SharpTwoPoint.optimalLogGap m M := by
  have hq0 := SharpTwoPoint.optimalWeight_nonneg hm hM
  have hq1 := SharpTwoPoint.optimalWeight_le_one hm hM
  exact ⟨isProbabilityMeasure_diracMixture hq0 hq1,
    diracMixture_Icc_eq_one hq0 hq1 hM,
    integrable_id_diracMixture hq0 hq1 hM,
    integrable_log_diracMixture hm hq0 hq1 hM,
    integral_log_gap_diracMixture_optimalWeight hm hM⟩

omit [IsProbabilityMeasure μ] in
/-- The additive-level gap is exactly the natural-log gap times `1 / ζ / log 2`. -/
theorem integral_levelI_gap_eq (ζ : ℝ) :
    levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ =
      (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) := by
  simp only [SafeAgents.Meas.levelI_eq_log_mul]
  rw [integral_const_mul]
  ring

/-- **Fixed-mean additive-level bound for an arbitrary probability measure.** -/
theorem integral_levelI_gap_le_chord {m M ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ ≤
      (1 / ζ) * (Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ)) / Real.log 2 := by
  rw [integral_levelI_gap_eq]
  have hgap := integral_log_gap_le_chord hm hM hμ hid hlog
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) ≤
      (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ)) :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * (Real.log (∫ x, x ∂μ) - logChord m M (∫ x, x ∂μ)) /
        Real.log 2 := by ring

/-- **Universal sharp additive-level bound for an arbitrary probability measure.** -/
theorem integral_levelI_gap_le_optimal {m M ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  rw [integral_levelI_gap_eq]
  have hgap := integral_log_gap_le_optimal hm hM hμ hid hlog
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  calc
    (1 / ζ / Real.log 2) *
        (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) ≤
      (1 / ζ / Real.log 2) * SharpTwoPoint.optimalLogGap m M :=
      mul_le_mul_of_nonneg_left hgap hc
    _ = (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by ring

/-- Universal additive-level bound with integrability derived from bounded support. -/
theorem integral_levelI_gap_le_optimal_of_ae {m M ζ : ℝ} (hζ : 0 < ζ)
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ ≤
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 :=
  integral_levelI_gap_le_optimal hζ hm hM hμ
    (integrable_id_of_ae_mem_Icc hμ) (integrable_log_of_ae_mem_Icc hm hμ)

/-- The optimal Dirac mixture also attains the additive-level sharp constant. -/
theorem integral_levelI_gap_diracMixture_optimalWeight (ζ : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    levelI ζ (∫ x, x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M)) -
        ∫ x, levelI ζ x ∂diracMixture m M (SharpTwoPoint.optimalWeight m M) =
      (1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2 := by
  let : IsProbabilityMeasure (diracMixture m M (SharpTwoPoint.optimalWeight m M)) :=
    isProbabilityMeasure_diracMixture (SharpTwoPoint.optimalWeight_nonneg hm hM)
      (SharpTwoPoint.optimalWeight_le_one hm hM)
  rw [integral_levelI_gap_eq, integral_log_gap_diracMixture_optimalWeight hm hM]
  ring

/-- A finite law pushed forward to `ℝ` satisfies all hypotheses of the arbitrary-measure
theorems, with integrability derived rather than assumed. -/
theorem finitePushforward_arbitraryMeasure_spec {Ω : Type} {law : SafeAgents.Meas ℝ Ω}
    (hlaw : SafeAgents.Meas.IsProb law) (X : Ω → ℝ) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) ∧
      SharpMeasureBridge.finitePushforward law X (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x) (SharpMeasureBridge.finitePushforward law X) ∧
      Integrable Real.log (SharpMeasureBridge.finitePushforward law X) := by
  let : IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) :=
    SharpMeasureBridge.isProbabilityMeasure_finitePushforward hlaw X
  have hae := SharpMeasureBridge.ae_finitePushforward_of_support_bounds hX
  exact ⟨inferInstance,
    SharpMeasureBridge.finitePushforward_Icc_eq_one hlaw X hX,
    integrable_id_of_ae_mem_Icc hae,
    integrable_log_of_ae_mem_Icc hm hae⟩

/-- Compatibility: the new arbitrary-measure proof recovers the sharp bound for every
finite-law pushforward, without using the finite-support Jensen proof. -/
theorem integral_log_gap_le_optimal_finitePushforward_of_arbitraryMeasure
    {Ω : Type} {law : SafeAgents.Meas ℝ Ω} (hlaw : SafeAgents.Meas.IsProb law)
    (X : Ω → ℝ) {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hX : ∀ ω ∈ law.support, m ≤ X ω ∧ X ω ≤ M) :
    Real.log (∫ x, x ∂SharpMeasureBridge.finitePushforward law X) -
        ∫ x, Real.log x ∂SharpMeasureBridge.finitePushforward law X ≤
      SharpTwoPoint.optimalLogGap m M := by
  let : IsProbabilityMeasure (SharpMeasureBridge.finitePushforward law X) :=
    SharpMeasureBridge.isProbabilityMeasure_finitePushforward hlaw X
  exact integral_log_gap_le_optimal_of_ae hm hM
    (SharpMeasureBridge.ae_finitePushforward_of_support_bounds hX)

end SafeAgents.SharpMeasure

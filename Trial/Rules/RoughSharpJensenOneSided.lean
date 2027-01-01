import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# One-sided quantitative variance bounds for the logarithmic Jensen gap

The lower quadratic support needs only a positive lower bound on the support,
and the upper quadratic support needs only positivity and an upper bound.
All integrability hypotheses are explicit; the centered second moment is
 derived from integrability of the identity and of the raw second moment.
-/

namespace SafeAgents.SharpMeasureVarianceOneSided

open MeasureTheory Set Function
open SafeAgents.SharpMeasureVariance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A one-sided lower support bound gives the same lower bound for the mean. -/
theorem lower_endpoint_le_mean_of_ae {m : ℝ}
    (hμ : ∀ᵐ x ∂μ, m ≤ x) (hid : Integrable (fun x : ℝ => x) μ) :
    m ≤ mean μ := by
  have h := integral_mono_ae (integrable_const (μ := μ) m) hid hμ
  simpa only [mean, integral_const, probReal_univ, one_smul] using h

/-- A one-sided upper support bound gives the same upper bound for the mean. -/
theorem mean_le_upper_endpoint_of_ae {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ≤ M) (hid : Integrable (fun x : ℝ => x) μ) :
    mean μ ≤ M := by
  have h := integral_mono_ae hid (integrable_const (μ := μ) M) hμ
  simpa only [mean, integral_const, probReal_univ, one_smul] using h

/-- Integrability of `x` and `x²` implies integrability of the centered square. -/
theorem integrable_sq_sub_mean_of_integrable_sq
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ := by
  have heq : (fun x : ℝ => (x - mean μ) ^ 2) =
      (fun x => x ^ 2 - (2 * mean μ) * x + (mean μ) ^ 2) := by
    funext x
    ring
  rw [heq]
  exact (hsq.sub (hid.const_mul (2 * mean μ))).add
    (integrable_const (μ := μ) ((mean μ) ^ 2))

/-- Conversely, the centered square and the identity give the raw second moment. -/
theorem integrable_sq_of_integrable_sq_sub_mean
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    Integrable (fun x : ℝ => x ^ 2) μ := by
  have heq : (fun x : ℝ => x ^ 2) =
      (fun x => (x - mean μ) ^ 2 + (2 * mean μ) * x - (mean μ) ^ 2) := by
    funext x
    ring
  rw [heq]
  exact (hsq.add (hid.const_mul (2 * mean μ))).sub
    (integrable_const (μ := μ) ((mean μ) ^ 2))

/-- **Upper variance bound with only a lower support bound.**
No upper bound on the support is used. -/
theorem logGap_le_variance_div_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    logGap μ ≤ variance μ / (2 * m ^ 2) := by
  have hmeanlo : m ≤ mean μ := lower_endpoint_le_mean_of_ae hμ hid
  have hcentered : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ :=
    integrable_sq_sub_mean_of_integrable_sq hid hsq
  have hpoint : (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ -
      (x - mean μ) ^ 2 / (2 * m ^ 2)) ≤ᵐ[μ] (fun x => Real.log x) := by
    filter_upwards [hμ] with x hx
    exact SafeAgents.SharpVariance.tangent_sub_quadratic_le_log_of_lower hm hmeanlo hx
  have havg := integral_mono_ae
    (SafeAgents.SharpMeasureVariance.integrable_tangent_sub_quadratic
      (μ := μ) m hid hcentered) hlog hpoint
  rw [SafeAgents.SharpMeasureVariance.integral_tangent_sub_quadratic
    m hid hcentered] at havg
  dsimp only [logGap]
  linarith

/-- **Lower variance bound with only an upper support bound.**
The positive mean is explicit; no positive lower support bound is used. -/
theorem variance_div_le_logGap_of_ae_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hmean : 0 < mean μ)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    variance μ / (2 * M ^ 2) ≤ logGap μ := by
  have hmeanhi : mean μ ≤ M :=
    mean_le_upper_endpoint_of_ae (hμ.mono (fun _ hx => hx.2)) hid
  have hcentered : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ :=
    integrable_sq_sub_mean_of_integrable_sq hid hsq
  have hpoint : (fun x : ℝ => Real.log x) ≤ᵐ[μ]
      (fun x => Real.log (mean μ) + (x - mean μ) / mean μ -
        (x - mean μ) ^ 2 / (2 * M ^ 2)) := by
    filter_upwards [hμ] with x hx
    exact SafeAgents.SharpVariance.log_le_tangent_sub_quadratic_of_upper
      hmean hx.1 hmeanhi hx.2
  have havg := integral_mono_ae hlog
    (SafeAgents.SharpMeasureVariance.integrable_tangent_sub_quadratic
      (μ := μ) M hid hcentered) hpoint
  rw [SafeAgents.SharpMeasureVariance.integral_tangent_sub_quadratic
    M hid hcentered] at havg
  dsimp only [logGap]
  linarith

/-- The lower-support bound in fully expanded integral notation. -/
theorem integral_log_gap_le_variance_div_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) ≤
      (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * m ^ 2) := by
  simpa only [mean, variance, logGap] using
    (logGap_le_variance_div_of_ae_lower (μ := μ) hm hμ hid hlog hsq)

/-- The upper-support bound in fully expanded integral notation. -/
theorem variance_div_le_integral_log_gap_of_ae_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hmean : 0 < ∫ x, x ∂μ)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) := by
  simpa only [mean, variance, logGap] using
    (variance_div_le_logGap_of_ae_upper (μ := μ) hμ hmean hid hlog hsq)

omit [IsProbabilityMeasure μ] in
/-- A zero centered second moment is equivalent to a.e. constancy at the mean. -/
theorem variance_eq_zero_iff_ae_eq_const_of_integrable
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    variance μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  constructor
  · intro hv
    have hzero : (fun x : ℝ => (x - mean μ) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (x - mean μ)) hsq).mp hv
    filter_upwards [hzero] with x hx
    change (x - mean μ) ^ 2 = 0 at hx
    change x = mean μ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hconst
    have hzero : (fun x : ℝ => (x - mean μ) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hconst] with x hx
      change x = mean μ at hx
      change (x - mean μ) ^ 2 = 0
      rw [hx]
      simp
    unfold variance
    rw [integral_congr_ae hzero]
    simp

/-- A.e. constancy at the mean makes the logarithmic gap zero. -/
theorem logGap_eq_zero_of_ae_eq_const
    (hconst : (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ)) :
    logGap μ = 0 := by
  have hlog_eq : (fun x => Real.log x) =ᵐ[μ]
      (fun _ => Real.log (mean μ)) := by
    filter_upwards [hconst] with x hx
    exact congrArg Real.log hx
  have hint : (∫ x, Real.log x ∂μ) = Real.log (mean μ) := by
    rw [integral_congr_ae hlog_eq]
    simp
  dsimp only [logGap]
  rw [hint]
  ring

/-- Strict logarithmic Jensen dichotomy using only support in `[m,∞)`. -/
theorem ae_eq_const_or_logGap_pos_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) ∨ 0 < logGap μ := by
  have hsub : Set.Ici m ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx => hm.trans_le hx
  have hstrict : StrictConcaveOn ℝ (Set.Ici m) Real.log :=
    strictConcaveOn_log_Ioi.subset hsub (convex_Ici m)
  have hcont : ContinuousOn Real.log (Set.Ici m) := by
    apply Real.continuousOn_log.mono
    intro x hx
    exact (hm.trans_le hx).ne'
  have hlogcomp : Integrable (Real.log ∘ (fun x : ℝ => x)) μ := by
    simpa only [Function.comp_def, id_eq] using hlog
  have h := hstrict.ae_eq_const_or_lt_map_average hcont isClosed_Ici hμ hid hlogcomp
  simp only [average_eq_integral] at h
  simpa only [mean, logGap] using h.imp_right sub_pos.mpr

/-- Zero gap is equivalent to a.e. constancy with only a lower support bound. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  constructor
  · intro heq
    rcases ae_eq_const_or_logGap_pos_of_ae_lower hm hμ hid hlog with hconst | hpos
    · exact hconst
    · rw [heq] at hpos
      exact (lt_irrefl 0 hpos).elim
  · exact logGap_eq_zero_of_ae_eq_const

/-- Zero gap and zero variance coincide with only a lower support bound. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  (logGap_eq_zero_iff_ae_eq_const_of_ae_lower hm hμ hid hlog).trans
    (variance_eq_zero_iff_ae_eq_const_of_integrable
      (integrable_sq_sub_mean_of_integrable_sq hid hsq)).symm

/-- Positive variance gives a strictly positive gap with only a lower support bound. -/
theorem logGap_pos_of_variance_pos_of_ae_lower {m : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) (hv : 0 < variance μ) :
    0 < logGap μ := by
  rcases ae_eq_const_or_logGap_pos_of_ae_lower hm hμ hid hlog with hconst | hpos
  · have hzero : variance μ = 0 :=
      (variance_eq_zero_iff_ae_eq_const_of_integrable
        (integrable_sq_sub_mean_of_integrable_sq hid hsq)).mpr hconst
    linarith
  · exact hpos

/-- Positive variance gives a strictly positive gap from the one-sided lower bound. -/
theorem logGap_pos_of_variance_pos_of_ae_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hmean : 0 < mean μ)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) (hv : 0 < variance μ) :
    0 < logGap μ := by
  have hmeanhi : mean μ ≤ M :=
    mean_le_upper_endpoint_of_ae (hμ.mono (fun _ hx => hx.2)) hid
  have hM : 0 < M := hmean.trans_le hmeanhi
  have hden : 0 < 2 * M ^ 2 := by positivity
  exact (div_pos hv hden).trans_le
    (variance_div_le_logGap_of_ae_upper hμ hmean hid hlog hsq)

/-- Zero gap is equivalent to a.e. constancy with only an upper support bound. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_ae_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hmean : 0 < mean μ)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    logGap μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  have hcentered : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ :=
    integrable_sq_sub_mean_of_integrable_sq hid hsq
  constructor
  · intro hgap
    apply (variance_eq_zero_iff_ae_eq_const_of_integrable hcentered).mp
    have hlower := variance_div_le_logGap_of_ae_upper hμ hmean hid hlog hsq
    rw [hgap] at hlower
    have hmeanhi : mean μ ≤ M :=
      mean_le_upper_endpoint_of_ae (hμ.mono (fun _ hx => hx.2)) hid
    have hM : 0 < M := hmean.trans_le hmeanhi
    have hden : 0 < 2 * M ^ 2 := by positivity
    have hle : variance μ ≤ 0 := by
      have h := (div_le_iff₀ hden).mp hlower
      simpa using h
    exact le_antisymm hle SafeAgents.SharpMeasureVariance.variance_nonneg
  · exact logGap_eq_zero_of_ae_eq_const

/-- Zero gap and zero variance coincide with only an upper support bound. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_ae_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hmean : 0 < mean μ)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  (logGap_eq_zero_iff_ae_eq_const_of_ae_upper hμ hmean hid hlog hsq).trans
    (variance_eq_zero_iff_ae_eq_const_of_integrable
      (integrable_sq_sub_mean_of_integrable_sq hid hsq)).symm

/-- Every real function is integrable against a finite two-Dirac measure. -/
theorem integrable_diracMixture_of_any (m M q : ℝ) (f : ℝ → ℝ) :
    Integrable f (SafeAgents.SharpMeasure.diracMixture m M q) := by
  rw [SafeAgents.SharpMeasure.diracMixture]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- A measurable predicate holding at both Dirac points holds almost everywhere. -/
theorem ae_diracMixture_of_endpoint_property {m M q : ℝ} {p : ℝ → Prop}
    (hp : MeasurableSet {x | p x}) (hpm : p m) (hpM : p M) :
    ∀ᵐ x ∂SafeAgents.SharpMeasure.diracMixture m M q, p x := by
  rw [SafeAgents.SharpMeasure.diracMixture, MeasureTheory.ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hp).2 hpm) _,
    Measure.ae_smul_measure ((ae_dirac_iff hp).2 hpM) _⟩

/-- Equal-weight two-point example for the lower-support theorem.  The endpoint
`M` is arbitrary above `m`; no upper support hypothesis enters the proof. -/
theorem logGap_equalDiracMixture_le_variance_div_of_lower_only {m M : ℝ}
    (hm : 0 < m) (hM : m < M) :
    logGap (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ≤
      variance (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) /
        (2 * m ^ 2) := by
  let : IsProbabilityMeasure (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) :=
    SafeAgents.SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)
  exact logGap_le_variance_div_of_ae_lower hm
    (ae_diracMixture_of_endpoint_property measurableSet_Ici le_rfl hM.le)
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) (fun x => x))
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) Real.log)
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) (fun x => x ^ 2))

/-- Equal-weight two-point example for the upper-support theorem.  The lower
endpoint can be arbitrarily small and positive; no lower support bound enters
the quadratic estimate. -/
theorem variance_div_le_logGap_equalDiracMixture_of_upper_only {m M : ℝ}
    (hm : 0 < m) (hM : m < M) :
    variance (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) /
        (2 * M ^ 2) ≤
      logGap (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) := by
  let : IsProbabilityMeasure (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) :=
    SafeAgents.SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)
  have hμ : ∀ᵐ x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ),
      0 < x ∧ x ≤ M :=
    ae_diracMixture_of_endpoint_property
      (show MeasurableSet {x : ℝ | 0 < x ∧ x ≤ M} by measurability)
      ⟨hm, hM.le⟩ ⟨hm.trans hM, le_rfl⟩
  have hmean : 0 < mean (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) := by
    rw [SafeAgents.SharpMeasureVariance.mean_equalDiracMixture]
    have hMpos : 0 < M := hm.trans hM
    positivity
  exact variance_div_le_logGap_of_ae_upper hμ hmean
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) (fun x => x))
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) Real.log)
    (integrable_diracMixture_of_any m M (1 / 2 : ℝ) (fun x => x ^ 2))

end SafeAgents.SharpMeasureVarianceOneSided

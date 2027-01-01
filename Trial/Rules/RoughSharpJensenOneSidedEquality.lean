import Trial.Rules.RoughSharpJensenMeasureVariance

/-!
# One-sided equality and strictness for the logarithmic Jensen gap

The lower-support results use strict concavity on the closed half-line `[m, ∞)`.
The lemmas taking a lower variance bound as an argument are deliberately independent
of any support hypothesis; they apply directly to a one-sided upper-support bound.
-/

namespace SafeAgents.SharpMeasureVarianceOneSidedEquality

open MeasureTheory Set Function
open SafeAgents.SharpMeasureVariance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Strict logarithmic Jensen dichotomy using only a positive lower support bound. -/
theorem ae_eq_const_or_logGap_pos_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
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

/-- A.e. constancy at the mean makes the logarithmic Jensen gap zero.  No support or
integrability hypothesis is needed beyond the probability-measure instance. -/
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
  simp only [logGap, hint, sub_self]

/-- The logarithmic Jensen gap vanishes exactly under a.e. constancy when only a
positive lower support bound is assumed. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  constructor
  · intro heq
    rcases ae_eq_const_or_logGap_pos_of_lower hm hμ hid hlog with hconst | hpos
    · exact hconst
    · rw [heq] at hpos
      exact (lt_irrefl 0 hpos).elim
  · exact logGap_eq_zero_of_ae_eq_const

/-- A non-a.e.-constant law with only a positive lower support bound has strictly
positive logarithmic Jensen gap. -/
theorem logGap_pos_of_not_ae_eq_const_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hne : ¬(fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ)) :
    0 < logGap μ := by
  rcases ae_eq_const_or_logGap_pos_of_lower hm hμ hid hlog with hconst | hpos
  · exact (hne hconst).elim
  · exact hpos

/-- Zero centered second moment is equivalent to a.e. constancy whenever the
centered square is integrable; no bounded-support hypothesis is needed. -/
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

/-- On a positive lower half-line, gap zero and variance zero coincide. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  (logGap_eq_zero_iff_ae_eq_const_of_lower hm hμ hid hlog).trans
    (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).symm

/-- Positive variance gives a strictly positive gap using only a positive lower
support bound, not an upper endpoint or a quantitative lower variance bound. -/
theorem logGap_pos_of_variance_pos_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ)
    (hv : 0 < variance μ) : 0 < logGap μ := by
  apply logGap_pos_of_not_ae_eq_const_of_lower hm hμ hid hlog
  intro hconst
  have hzero : variance μ = 0 :=
    (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).mpr hconst
  linarith

/-- Any proved lower variance bound with nonzero endpoint gives strictness. -/
theorem logGap_pos_of_variance_pos_of_lower_bound {M : ℝ} (hM : M ≠ 0)
    (hbound : variance μ / (2 * M ^ 2) ≤ logGap μ)
    (hv : 0 < variance μ) : 0 < logGap μ := by
  have hden : 0 < 2 * M ^ 2 := by positivity
  exact (div_pos hv hden).trans_le hbound

/-- Any proved lower variance bound with nonzero endpoint yields the equality
characterization, with no additional support hypothesis. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_lower_bound {M : ℝ} (hM : M ≠ 0)
    (hbound : variance μ / (2 * M ^ 2) ≤ logGap μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    logGap μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  constructor
  · intro hgap
    apply (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).mp
    have hle : variance μ / (2 * M ^ 2) ≤ 0 := hbound.trans_eq hgap
    have hden : 0 < 2 * M ^ 2 := by positivity
    have hvarle : variance μ ≤ 0 := by
      have h := (div_le_iff₀ hden).mp hle
      simpa using h
    exact le_antisymm hvarle SharpMeasureVariance.variance_nonneg
  · exact logGap_eq_zero_of_ae_eq_const

/-- Any proved lower variance bound with nonzero endpoint identifies zero gap with
zero variance. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_lower_bound {M : ℝ} (hM : M ≠ 0)
    (hbound : variance μ / (2 * M ^ 2) ≤ logGap μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  (logGap_eq_zero_iff_ae_eq_const_of_lower_bound hM hbound hsq).trans
    (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).symm

/-- A lower endpoint bound for the mean needs no upper support bound. -/
theorem lower_endpoint_le_mean_of_lower {m : ℝ}
    (hμ : ∀ᵐ x ∂μ, m ≤ x) (hid : Integrable (fun x : ℝ => x) μ) :
    m ≤ mean μ := by
  have h := integral_mono_ae (integrable_const (μ := μ) m) hid hμ
  simpa only [integral_const, probReal_univ, one_smul, mean] using h

/-- An upper endpoint bound for the mean needs no lower support bound. -/
theorem mean_le_upper_endpoint_of_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ≤ M) (hid : Integrable (fun x : ℝ => x) μ) :
    mean μ ≤ M := by
  have h := integral_mono_ae hid (integrable_const (μ := μ) M) hμ
  simpa only [integral_const, probReal_univ, one_smul, mean] using h

/-- Positive lower support makes the mean positive. -/
theorem mean_pos_of_lower {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x) (hid : Integrable (fun x : ℝ => x) μ) :
    0 < mean μ :=
  hm.trans_le (lower_endpoint_le_mean_of_lower hμ hid)

/-- For a probability measure, a.e. strict positivity and integrability already
imply a strictly positive mean; no endpoint or separate mean hypothesis is needed. -/
theorem mean_pos_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) : 0 < mean μ := by
  rw [mean, integral_pos_iff_support_of_nonneg_ae
    (hpos.mono fun _ hx => hx.le) hid]
  have hIoi : μ (Set.Ioi 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp hpos
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ => x) := by
    intro x hx
    exact hx.ne'
  have hle : μ (Set.Ioi 0) ≤ μ (Function.support (fun x : ℝ => x)) :=
    measure_mono hsub
  rw [hIoi] at hle
  exact zero_lt_one.trans_le hle

/-- Centered-square integrability follows from integrability of `id` and `x²`. -/
theorem integrable_sq_sub_mean_of_integrable_id_sq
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

/-- The identity is integrable on bounded positive support, with no lower endpoint. -/
theorem integrable_id_of_ae_pos_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) :
    Integrable (fun x : ℝ => x) μ := by
  apply Integrable.of_bound measurable_id.aestronglyMeasurable |M|
  filter_upwards [hμ] with x hx
  have hM : 0 ≤ M := hx.1.le.trans hx.2
  rw [Real.norm_eq_abs]
  change |x| ≤ |M|
  rw [abs_of_pos hx.1, abs_of_nonneg hM]
  exact hx.2

/-- The square is integrable on bounded positive support, with no lower endpoint. -/
theorem integrable_sq_of_ae_pos_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) :
    Integrable (fun x : ℝ => x ^ 2) μ := by
  apply Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (M ^ 2)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa using pow_le_pow_left₀ hx.1.le hx.2 2

/-- All first- and centered-second-moment integrability needed on bounded positive
support follows from the support hypothesis alone. -/
theorem integrable_sq_sub_mean_of_ae_pos_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) :
    Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ :=
  integrable_sq_sub_mean_of_integrable_id_sq
    (integrable_id_of_ae_pos_upper hμ) (integrable_sq_of_ae_pos_upper hμ)

/-- The ordinary tangent line lies above `log` at every positive point. -/
theorem log_le_tangent_of_pos {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Real.log x ≤ Real.log μ + (x - μ) / μ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hμ)
  rw [Real.log_div hx.ne' hμ.ne'] at h
  have hdiv : x / μ - 1 = (x - μ) / μ := by
    field_simp [hμ.ne']
  rw [hdiv] at h
  linarith

/-- The ordinary tangent line is strict away from its tangency point. -/
theorem log_lt_tangent_of_pos {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x)
    (hne : x ≠ μ) :
    Real.log x < Real.log μ + (x - μ) / μ := by
  have hratio : x / μ ≠ 1 := by
    intro h
    apply hne
    exact (div_eq_one_iff_eq hμ.ne').mp h
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hμ) hratio
  rw [Real.log_div hx.ne' hμ.ne'] at h
  have hdiv : x / μ - 1 = (x - μ) / μ := by
    field_simp [hμ.ne']
  rw [hdiv] at h
  linarith

/-- The integral of the affine tangent is exactly `log` of the mean. -/
theorem integral_tangent_affine_eq
    (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, Real.log (mean μ) + (x - mean μ) / mean μ ∂μ) =
      Real.log (mean μ) := by
  have hdiv : Integrable (fun x : ℝ => (x - mean μ) / mean μ) μ :=
    (hid.sub (integrable_const (μ := μ) (mean μ))).div_const (mean μ)
  rw [integral_add (integrable_const (μ := μ) (Real.log (mean μ))) hdiv,
    SharpMeasureVariance.integral_centered_div_mean hid]
  simp

/-- Jensen nonnegativity needs only a.e. positivity, a positive mean, and the
two basic integrability hypotheses; no support endpoint is required. -/
theorem logGap_nonneg_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    0 ≤ logGap μ := by
  have hT : Integrable (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ) μ :=
    SharpMeasureVariance.integrable_tangent_affine (μ := μ) hid
  have hpoint : (fun x : ℝ => Real.log x) ≤ᵐ[μ]
      (fun x => Real.log (mean μ) + (x - mean μ) / mean μ) := by
    filter_upwards [hpos] with x hx
    exact log_le_tangent_of_pos hmean hx
  have havg := integral_mono_ae hlog hT hpoint
  rw [integral_tangent_affine_eq hid] at havg
  unfold logGap
  linarith

/-- **One-sided equality characterization.**  With a.e. positive support and
positive mean, the logarithmic Jensen gap is zero exactly for an a.e.-constant
law.  Neither a lower nor an upper endpoint is needed. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  have hT : Integrable (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ) μ :=
    SharpMeasureVariance.integrable_tangent_affine (μ := μ) hid
  have hpoint : (fun x : ℝ => Real.log x) ≤ᵐ[μ]
      (fun x => Real.log (mean μ) + (x - mean μ) / mean μ) := by
    filter_upwards [hpos] with x hx
    exact log_le_tangent_of_pos hmean hx
  constructor
  · intro hgap
    have hint : (∫ x, Real.log x ∂μ) =
        ∫ x, Real.log (mean μ) + (x - mean μ) / mean μ ∂μ := by
      rw [integral_tangent_affine_eq hid]
      unfold logGap at hgap
      linarith
    have heq : (fun x : ℝ => Real.log x) =ᵐ[μ]
        (fun x => Real.log (mean μ) + (x - mean μ) / mean μ) :=
      (integral_eq_iff_of_ae_le hlog hT hpoint).mp hint
    filter_upwards [heq, hpos] with x hxeq hxpos
    change x = mean μ
    by_contra hxne
    exact (log_lt_tangent_of_pos hmean hxpos hxne).ne hxeq
  · exact logGap_eq_zero_of_ae_eq_const

/-- Gap zero and variance zero coincide under only a.e. positivity, positive mean,
and centered-square integrability. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  (logGap_eq_zero_iff_ae_eq_const_of_pos hmean hpos hid hlog).trans
    (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).symm

/-- Strict Jensen dichotomy on an arbitrary a.e.-positive support with positive mean. -/
theorem ae_eq_const_or_logGap_pos_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) ∨ 0 < logGap μ := by
  by_cases hconst : (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ)
  · exact Or.inl hconst
  · refine Or.inr ?_
    by_contra hnot
    have hgap : logGap μ = 0 :=
      le_antisymm (le_of_not_gt hnot) (logGap_nonneg_of_pos hmean hpos hid hlog)
    exact hconst ((logGap_eq_zero_iff_ae_eq_const_of_pos hmean hpos hid hlog).mp hgap)

/-- Nonconstancy gives a strictly positive gap without any support endpoint. -/
theorem logGap_pos_of_not_ae_eq_const_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hne : ¬(fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ)) :
    0 < logGap μ := by
  rcases ae_eq_const_or_logGap_pos_of_pos hmean hpos hid hlog with hconst | hposgap
  · exact (hne hconst).elim
  · exact hposgap

/-- Positive variance gives a strictly positive gap with no support endpoint. -/
theorem logGap_pos_of_variance_pos_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ)
    (hv : 0 < variance μ) : 0 < logGap μ := by
  apply logGap_pos_of_not_ae_eq_const_of_pos hmean hpos hid hlog
  intro hconst
  have hzero : variance μ = 0 :=
    (variance_eq_zero_iff_ae_eq_const_of_integrable hsq).mpr hconst
  linarith

/-- Jensen nonnegativity with no endpoint and no separately assumed positive mean. -/
theorem logGap_nonneg_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    0 ≤ logGap μ :=
  logGap_nonneg_of_pos (mean_pos_of_ae_pos hpos hid) hpos hid hlog

/-- Equality characterization with no endpoint and no separately assumed positive mean. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) :=
  logGap_eq_zero_iff_ae_eq_const_of_pos (mean_pos_of_ae_pos hpos hid) hpos hid hlog

/-- Zero gap iff zero variance with no endpoint and no separate mean hypothesis. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  logGap_eq_zero_iff_variance_eq_zero_of_pos (mean_pos_of_ae_pos hpos hid)
    hpos hid hlog hsq

/-- Strict Jensen dichotomy with no endpoint and no separate mean hypothesis. -/
theorem ae_eq_const_or_logGap_pos_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) ∨ 0 < logGap μ :=
  ae_eq_const_or_logGap_pos_of_pos (mean_pos_of_ae_pos hpos hid) hpos hid hlog

/-- Positive variance gives strict gap positivity with no endpoint and no separate
positive-mean hypothesis. -/
theorem logGap_pos_of_variance_pos_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ)
    (hv : 0 < variance μ) : 0 < logGap μ :=
  logGap_pos_of_variance_pos_of_pos (mean_pos_of_ae_pos hpos hid) hpos hid hlog hsq hv

/-- Equality characterization with only bounded positive upper support; first and
second moment integrability are derived, while logarithmic integrability remains
explicit because values may approach zero. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) :=
  logGap_eq_zero_iff_ae_eq_const_of_ae_pos (hμ.mono fun _ hx => hx.1)
    (integrable_id_of_ae_pos_upper hμ) hlog

/-- Zero gap iff zero variance with only bounded positive upper support. -/
theorem logGap_eq_zero_iff_variance_eq_zero_of_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hlog : Integrable Real.log μ) :
    logGap μ = 0 ↔ variance μ = 0 :=
  logGap_eq_zero_iff_variance_eq_zero_of_ae_pos (hμ.mono fun _ hx => hx.1)
    (integrable_id_of_ae_pos_upper hμ) hlog (integrable_sq_sub_mean_of_ae_pos_upper hμ)

/-- Positive variance gives a strictly positive gap with only bounded positive
upper support and explicit logarithmic integrability. -/
theorem logGap_pos_of_variance_pos_of_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hlog : Integrable Real.log μ)
    (hv : 0 < variance μ) : 0 < logGap μ :=
  logGap_pos_of_variance_pos_of_ae_pos (hμ.mono fun _ hx => hx.1)
    (integrable_id_of_ae_pos_upper hμ) hlog (integrable_sq_sub_mean_of_ae_pos_upper hμ) hv

/-- Lower-support strictness with the centered-square hypothesis derived from `L²`. -/
theorem logGap_pos_of_variance_pos_of_lower_of_sq {m : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, m ≤ x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => x ^ 2) μ)
    (hv : 0 < variance μ) : 0 < logGap μ :=
  logGap_pos_of_variance_pos_of_lower hm hμ hid hlog
    (integrable_sq_sub_mean_of_integrable_id_sq hid hsq) hv

/-- Expanded-integral equality characterization on arbitrary positive support. -/
theorem integral_log_gap_eq_zero_iff_ae_eq_const_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ y, y ∂μ) := by
  simpa only [mean, logGap] using
    (logGap_eq_zero_iff_ae_eq_const_of_pos (μ := μ) hmean hpos hid hlog)

/-- Expanded-integral strictness from positive variance on arbitrary positive support. -/
theorem integral_log_gap_pos_of_variance_pos_of_pos (hmean : 0 < mean μ)
    (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ)
    (hv : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  simpa only [mean, variance, logGap] using
    (logGap_pos_of_variance_pos_of_pos (μ := μ) hmean hpos hid hlog hsq hv)

/-- Expanded-integral equality characterization with no endpoint or separate mean
hypothesis. -/
theorem integral_log_gap_eq_zero_iff_ae_eq_const_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ) :
    Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ y, y ∂μ) := by
  simpa only [mean, logGap] using
    (logGap_eq_zero_iff_ae_eq_const_of_ae_pos (μ := μ) hpos hid hlog)

/-- Expanded-integral strictness with no endpoint or separate mean hypothesis. -/
theorem integral_log_gap_pos_of_variance_pos_of_ae_pos (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ)
    (hv : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  simpa only [mean, variance, logGap] using
    (logGap_pos_of_variance_pos_of_ae_pos (μ := μ) hpos hid hlog hsq hv)

/-- Expanded-integral strictness with only bounded positive upper support. -/
theorem integral_log_gap_pos_of_variance_pos_of_upper {M : ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 < x ∧ x ≤ M) (hlog : Integrable Real.log μ)
    (hv : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  simpa only [mean, variance, logGap] using
    (logGap_pos_of_variance_pos_of_upper (μ := μ) hμ hlog hv)

/-! ## General measurable random variables via pushforward -/

namespace Map

open MeasureTheory Set Function
open SafeAgents.SharpMeasureVariance

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {X : Ω → ℝ}

/-- Integrability of a real function against the law of `X` is equivalent to
integrability of its composition with `X`. -/
theorem integrable_map_iff (hX : Measurable X) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (Measure.map X ν)) :
    Integrable f (Measure.map X ν) ↔ Integrable (f ∘ X) ν :=
  MeasureTheory.integrable_map_measure hf hX.aemeasurable

/-- The identity is integrable against the law of `X` iff `X` is integrable. -/
theorem integrable_id_map_iff (hX : Measurable X) :
    Integrable (fun x : ℝ => x) (Measure.map X ν) ↔ Integrable X ν := by
  simpa only [Function.comp_def, id_eq] using
    (integrable_map_iff hX (fun x : ℝ => x) measurable_id.aestronglyMeasurable)

/-- The logarithm is integrable against the law of `X` iff `log ∘ X` is integrable. -/
theorem integrable_log_map_iff (hX : Measurable X) :
    Integrable Real.log (Measure.map X ν) ↔
      Integrable (fun ω => Real.log (X ω)) ν := by
  simpa only [Function.comp_def] using
    (integrable_map_iff hX Real.log Real.measurable_log.aestronglyMeasurable)

/-- A centered square is integrable against the law of `X` iff its composition
with `X` is integrable. -/
theorem integrable_centered_sq_map_iff (hX : Measurable X) (c : ℝ) :
    Integrable (fun x : ℝ => (x - c) ^ 2) (Measure.map X ν) ↔
      Integrable (fun ω => (X ω - c) ^ 2) ν := by
  simpa only [Function.comp_def] using
    (integrable_map_iff hX (fun x : ℝ => (x - c) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable)

/-- The mean of the pushforward law is the integral of `X`. -/
theorem integral_id_map (hX : Measurable X) :
    (∫ x, x ∂Measure.map X ν) = ∫ ω, X ω ∂ν := by
  simpa only [Function.comp_apply, id_eq] using
    (MeasureTheory.integral_map hX.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable)

/-- Expected logarithms transport through the pushforward law. -/
theorem integral_log_map (hX : Measurable X) :
    (∫ x, Real.log x ∂Measure.map X ν) = ∫ ω, Real.log (X ω) ∂ν := by
  simpa only [Function.comp_apply] using
    (MeasureTheory.integral_map hX.aemeasurable
      (f := Real.log) Real.measurable_log.aestronglyMeasurable)

/-- Centered second moments transport through the pushforward law. -/
theorem integral_centered_sq_map (hX : Measurable X) (c : ℝ) :
    (∫ x, (x - c) ^ 2 ∂Measure.map X ν) = ∫ ω, (X ω - c) ^ 2 ∂ν := by
  simpa only [Function.comp_apply] using
    (MeasureTheory.integral_map hX.aemeasurable
      (f := fun x : ℝ => (x - c) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable)

/-- The pushforward mean in the `SharpMeasureVariance` API. -/
theorem mean_map (hX : Measurable X) :
    mean (Measure.map X ν) = ∫ ω, X ω ∂ν :=
  integral_id_map hX

/-- The pushforward logarithmic Jensen gap in original-sample notation. -/
theorem logGap_map (hX : Measurable X) :
    logGap (Measure.map X ν) =
      Real.log (∫ ω, X ω ∂ν) - ∫ ω, Real.log (X ω) ∂ν := by
  simp only [logGap, mean_map hX, integral_log_map hX]

/-- The pushforward variance with its centering written using the pushforward mean. -/
theorem variance_map_centered (hX : Measurable X) :
    variance (Measure.map X ν) =
      ∫ ω, (X ω - mean (Measure.map X ν)) ^ 2 ∂ν := by
  simpa only [variance, Function.comp_apply] using
    integral_centered_sq_map hX (mean (Measure.map X ν))

/-- The pushforward variance in original-sample notation. -/
theorem variance_map (hX : Measurable X) :
    variance (Measure.map X ν) =
      ∫ ω, (X ω - (∫ y, X y ∂ν)) ^ 2 ∂ν := by
  rw [variance_map_centered hX]
  simp only [mean_map hX]

/-- Almost-everywhere membership in a measurable set transports through `Measure.map`. -/
theorem ae_map_mem_iff (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) :
    (∀ᵐ x ∂Measure.map X ν, x ∈ s) ↔ ∀ᵐ ω ∂ν, X ω ∈ s :=
  MeasureTheory.ae_map_iff hX.aemeasurable hs

/-- A lower support bound for the law is exactly a lower bound for `X` a.e. -/
theorem ae_lower_map_iff (hX : Measurable X) {m : ℝ} :
    (∀ᵐ x ∂Measure.map X ν, m ≤ x) ↔ ∀ᵐ ω ∂ν, m ≤ X ω := by
  simpa only [Set.mem_Ici] using ae_map_mem_iff hX (measurableSet_Ici (a := m))

/-- An upper support bound for the law is exactly an upper bound for `X` a.e. -/
theorem ae_upper_map_iff (hX : Measurable X) {M : ℝ} :
    (∀ᵐ x ∂Measure.map X ν, x ≤ M) ↔ ∀ᵐ ω ∂ν, X ω ≤ M := by
  simpa only [Set.mem_Iic] using ae_map_mem_iff hX (measurableSet_Iic (a := M))

/-- Strict positivity for the law is exactly strict positivity of `X` a.e. -/
theorem ae_pos_map_iff (hX : Measurable X) :
    (∀ᵐ x ∂Measure.map X ν, 0 < x) ↔ ∀ᵐ ω ∂ν, 0 < X ω := by
  simpa only [Set.mem_Ioi] using ae_map_mem_iff hX (measurableSet_Ioi (a := (0 : ℝ)))

/-- Bounded positive support transports through the pushforward law. -/
theorem ae_pos_upper_map_iff (hX : Measurable X) {M : ℝ} :
    (∀ᵐ x ∂Measure.map X ν, 0 < x ∧ x ≤ M) ↔
      ∀ᵐ ω ∂ν, 0 < X ω ∧ X ω ≤ M := by
  simpa only [Set.mem_Ioc] using
    ae_map_mem_iff hX (measurableSet_Ioc (a := (0 : ℝ)) (b := M))

/-- A.e. constancy of the identity under the law is a.e. constancy of `X`. -/
theorem ae_eq_const_map_iff (hX : Measurable X) (c : ℝ) :
    (fun x : ℝ => x) =ᵐ[Measure.map X ν] Function.const ℝ c ↔
      X =ᵐ[ν] Function.const Ω c := by
  simpa only [Filter.EventuallyEq, Function.const_apply] using
    (MeasureTheory.ae_map_iff (μ := ν) (f := X) (p := fun x => x = c)
      hX.aemeasurable (measurableSet_singleton c))

/-- Equality characterization for a general measurable `X` with only a positive
lower support bound. -/
theorem logGap_map_eq_zero_iff_ae_eq_const_of_lower {m : ℝ} (hX : Measurable X)
    (hm : 0 < m) (hsupport : ∀ᵐ ω ∂ν, m ≤ X ω)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν) :
    logGap (Measure.map X ν) = 0 ↔
      X =ᵐ[ν] Function.const Ω (∫ ω, X ω ∂ν) := by
  have hsupmap : ∀ᵐ x ∂Measure.map X ν, m ≤ x :=
    (ae_lower_map_iff hX).mpr hsupport
  have hidmap : Integrable (fun x : ℝ => x) (Measure.map X ν) :=
    (integrable_id_map_iff hX).mpr hid
  have hlogmap : Integrable Real.log (Measure.map X ν) :=
    (integrable_log_map_iff hX).mpr hlog
  have h := logGap_eq_zero_iff_ae_eq_const_of_lower
    (μ := Measure.map X ν) hm hsupmap hidmap hlogmap
  rw [mean_map hX] at h
  exact h.trans (ae_eq_const_map_iff hX _)

/-- Expanded-integral equality characterization for a general measurable `X`
with only a positive lower support bound. -/
theorem integral_log_gap_map_eq_zero_iff_ae_eq_const_of_lower {m : ℝ}
    (hX : Measurable X) (hm : 0 < m) (hsupport : ∀ᵐ ω ∂ν, m ≤ X ω)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν) :
    Real.log (∫ ω, X ω ∂ν) - (∫ ω, Real.log (X ω) ∂ν) = 0 ↔
      X =ᵐ[ν] Function.const Ω (∫ ω, X ω ∂ν) := by
  rw [← logGap_map hX]
  exact logGap_map_eq_zero_iff_ae_eq_const_of_lower hX hm hsupport hid hlog

/-- Zero pushforward variance is equivalent to a.e. constancy of `X`, given only
integrability of the centered square. -/
theorem variance_map_eq_zero_iff_ae_eq_const_of_integrable (hX : Measurable X)
    (hsq : Integrable (fun ω => (X ω - (∫ y, X y ∂ν)) ^ 2) ν) :
    variance (Measure.map X ν) = 0 ↔
      X =ᵐ[ν] Function.const Ω (∫ ω, X ω ∂ν) := by
  have hsqmap : Integrable (fun x : ℝ => (x - mean (Measure.map X ν)) ^ 2)
      (Measure.map X ν) := by
    rw [mean_map hX]
    exact (integrable_centered_sq_map_iff hX _).mpr hsq
  have h := variance_eq_zero_iff_ae_eq_const_of_integrable
    (μ := Measure.map X ν) hsqmap
  rw [mean_map hX] at h
  exact h.trans (ae_eq_const_map_iff hX _)

/-- Positive variance of a general measurable `X` gives a strictly positive gap
under only a positive lower support bound. -/
theorem logGap_map_pos_of_variance_pos_of_lower {m : ℝ} (hX : Measurable X)
    (hm : 0 < m) (hsupport : ∀ᵐ ω ∂ν, m ≤ X ω)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν)
    (hsq : Integrable (fun ω => (X ω - (∫ y, X y ∂ν)) ^ 2) ν)
    (hv : 0 < ∫ ω, (X ω - (∫ y, X y ∂ν)) ^ 2 ∂ν) :
    0 < logGap (Measure.map X ν) := by
  have hsupmap : ∀ᵐ x ∂Measure.map X ν, m ≤ x :=
    (ae_lower_map_iff hX).mpr hsupport
  have hidmap : Integrable (fun x : ℝ => x) (Measure.map X ν) :=
    (integrable_id_map_iff hX).mpr hid
  have hlogmap : Integrable Real.log (Measure.map X ν) :=
    (integrable_log_map_iff hX).mpr hlog
  have hsqmap : Integrable (fun x : ℝ => (x - mean (Measure.map X ν)) ^ 2)
      (Measure.map X ν) := by
    rw [mean_map hX]
    exact (integrable_centered_sq_map_iff hX _).mpr hsq
  have hvmap : 0 < variance (Measure.map X ν) := by
    rw [variance_map hX]
    exact hv
  exact logGap_pos_of_variance_pos_of_lower
    (μ := Measure.map X ν) hm hsupmap hidmap hlogmap hsqmap hvmap

/-- Equality characterization for a general measurable `X` with a.e. positive
support and positive mean; no support endpoint is required. -/
theorem logGap_map_eq_zero_iff_ae_eq_const_of_pos (hX : Measurable X)
    (hsupport : ∀ᵐ ω ∂ν, 0 < X ω) (hmean : 0 < ∫ ω, X ω ∂ν)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν) :
    logGap (Measure.map X ν) = 0 ↔
      X =ᵐ[ν] Function.const Ω (∫ ω, X ω ∂ν) := by
  have hposmap : ∀ᵐ x ∂Measure.map X ν, 0 < x :=
    (ae_pos_map_iff hX).mpr hsupport
  have hmeanmap : 0 < mean (Measure.map X ν) := by
    rwa [mean_map hX]
  have hidmap : Integrable (fun x : ℝ => x) (Measure.map X ν) :=
    (integrable_id_map_iff hX).mpr hid
  have hlogmap : Integrable Real.log (Measure.map X ν) :=
    (integrable_log_map_iff hX).mpr hlog
  have h := logGap_eq_zero_iff_ae_eq_const_of_pos
    (μ := Measure.map X ν) hmeanmap hposmap hidmap hlogmap
  rw [mean_map hX] at h
  exact h.trans (ae_eq_const_map_iff hX _)

/-- Expanded-integral equality characterization for general `X` on an a.e.-positive
support with positive mean. -/
theorem integral_log_gap_map_eq_zero_iff_ae_eq_const_of_pos (hX : Measurable X)
    (hsupport : ∀ᵐ ω ∂ν, 0 < X ω) (hmean : 0 < ∫ ω, X ω ∂ν)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν) :
    Real.log (∫ ω, X ω ∂ν) - (∫ ω, Real.log (X ω) ∂ν) = 0 ↔
      X =ᵐ[ν] Function.const Ω (∫ ω, X ω ∂ν) := by
  rw [← logGap_map hX]
  exact logGap_map_eq_zero_iff_ae_eq_const_of_pos hX hsupport hmean hid hlog

/-- Positive variance gives a strictly positive gap for general measurable `X`
with a.e. positive support and positive mean, without any support endpoint. -/
theorem logGap_map_pos_of_variance_pos_of_pos (hX : Measurable X)
    (hsupport : ∀ᵐ ω ∂ν, 0 < X ω) (hmean : 0 < ∫ ω, X ω ∂ν)
    (hid : Integrable X ν) (hlog : Integrable (fun ω => Real.log (X ω)) ν)
    (hsq : Integrable (fun ω => (X ω - (∫ y, X y ∂ν)) ^ 2) ν)
    (hv : 0 < ∫ ω, (X ω - (∫ y, X y ∂ν)) ^ 2 ∂ν) :
    0 < logGap (Measure.map X ν) := by
  have hposmap : ∀ᵐ x ∂Measure.map X ν, 0 < x :=
    (ae_pos_map_iff hX).mpr hsupport
  have hmeanmap : 0 < mean (Measure.map X ν) := by
    rwa [mean_map hX]
  have hidmap : Integrable (fun x : ℝ => x) (Measure.map X ν) :=
    (integrable_id_map_iff hX).mpr hid
  have hlogmap : Integrable Real.log (Measure.map X ν) :=
    (integrable_log_map_iff hX).mpr hlog
  have hsqmap : Integrable (fun x : ℝ => (x - mean (Measure.map X ν)) ^ 2)
      (Measure.map X ν) := by
    rw [mean_map hX]
    exact (integrable_centered_sq_map_iff hX _).mpr hsq
  have hvmap : 0 < variance (Measure.map X ν) := by
    rw [variance_map hX]
    exact hv
  exact logGap_pos_of_variance_pos_of_pos
    (μ := Measure.map X ν) hmeanmap hposmap hidmap hlogmap hsqmap hvmap

end Map

end SafeAgents.SharpMeasureVarianceOneSidedEquality

import Trial.Rules.RoughSharpJensenMeasureEquality
import Trial.Rules.RoughSharpJensenVariance

/-!
# Variance bounds for the logarithmic Jensen gap of an arbitrary measure

All integrability needed here follows from almost-everywhere support in a
positive compact interval.  The proofs integrate the pointwise quadratic
supports directly; no finite-support approximation is used.
-/

namespace SafeAgents.SharpMeasureVariance

open MeasureTheory Set Function
open SafeAgents

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The mean of the identity under a measure on `ℝ`. -/
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

/-- The centered second moment of the identity under a measure on `ℝ`. -/
noncomputable def variance (μ : Measure ℝ) : ℝ :=
  ∫ x, (x - mean μ) ^ 2 ∂μ

/-- The logarithmic Jensen gap of the identity under a measure on `ℝ`. -/
noncomputable def logGap (μ : Measure ℝ) : ℝ :=
  Real.log (mean μ) - ∫ x, Real.log x ∂μ

/-- Bounded a.e. support and the resulting endpoint bounds for the mean make the
centered square integrable. -/
theorem integrable_sq_sub_mean_of_ae_mem_Icc {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ := by
  have hid : Integrable (fun x : ℝ => x) μ :=
    SharpMeasure.integrable_id_of_ae_mem_Icc hμ
  have hmeanlo : m ≤ mean μ := SharpMeasure.lower_endpoint_le_integral_id hμ hid
  have hmeanhi : mean μ ≤ M := SharpMeasure.integral_id_le_upper_endpoint hμ hid
  have hmeas : Measurable (fun x : ℝ => (x - mean μ) ^ 2) :=
    (measurable_id.sub measurable_const).pow_const 2
  apply Integrable.of_bound hmeas.aestronglyMeasurable ((M - m) ^ 2)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [hx.1, hmeanhi]) (by linarith [hx.2, hmeanlo])

/-- The affine part of either quadratic tangent support is integrable. -/
theorem integrable_tangent_affine (hid : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ) μ :=
  (integrable_const (μ := μ) (Real.log (mean μ))).add
    ((hid.sub (integrable_const (μ := μ) (mean μ))).div_const (mean μ))

/-- The full tangent-minus-quadratic integrand is integrable when the centered
square is integrable. -/
theorem integrable_tangent_sub_quadratic (c : ℝ)
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    Integrable (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ -
      (x - mean μ) ^ 2 / (2 * c ^ 2)) μ :=
  (integrable_tangent_affine (μ := μ) hid).sub (hsq.div_const (2 * c ^ 2))

/-- The centered first moment vanishes. -/
theorem integral_sub_mean (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, (x - mean μ) ∂μ) = 0 := by
  rw [integral_sub hid (integrable_const (μ := μ) (mean μ))]
  simp [mean]

/-- The centered linear term in the tangent supports integrates to zero. -/
theorem integral_centered_div_mean (hid : Integrable (fun x : ℝ => x) μ) :
    (∫ x, (x - mean μ) / mean μ ∂μ) = 0 := by
  rw [integral_div, integral_sub_mean hid, zero_div]

omit [IsProbabilityMeasure μ] in
/-- Integration of the quadratic term is division of the centered second moment. -/
theorem integral_sq_sub_mean_div (c : ℝ) :
    (∫ x, (x - mean μ) ^ 2 / (2 * c ^ 2) ∂μ) = variance μ / (2 * c ^ 2) := by
  rw [integral_div]
  rfl

/-- The exact integral of a tangent-minus-quadratic support. -/
theorem integral_tangent_sub_quadratic (c : ℝ)
    (hid : Integrable (fun x : ℝ => x) μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    (∫ x, Real.log (mean μ) + (x - mean μ) / mean μ -
      (x - mean μ) ^ 2 / (2 * c ^ 2) ∂μ) =
        Real.log (mean μ) - variance μ / (2 * c ^ 2) := by
  rw [integral_sub (integrable_tangent_affine (μ := μ) hid)
    (hsq.div_const (2 * c ^ 2))]
  have hdiv : Integrable (fun x : ℝ => (x - mean μ) / mean μ) μ :=
    (hid.sub (integrable_const (μ := μ) (mean μ))).div_const (mean μ)
  rw [integral_add (integrable_const (μ := μ) (Real.log (mean μ))) hdiv]
  rw [integral_centered_div_mean hid, integral_sq_sub_mean_div]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Both variance bounds, with the three integrability hypotheses explicit. -/
theorem integral_log_gap_variance_bounds_of_integrable {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hid : Integrable (fun x : ℝ => x) μ) (hlog : Integrable Real.log μ)
    (hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ) :
    variance μ / (2 * M ^ 2) ≤ logGap μ ∧ logGap μ ≤ variance μ / (2 * m ^ 2) := by
  have hmeanlo : m ≤ mean μ := SharpMeasure.lower_endpoint_le_integral_id hμ hid
  have hmeanhi : mean μ ≤ M := SharpMeasure.integral_id_le_upper_endpoint hμ hid
  have hpoint_upper : (fun x : ℝ => Real.log x) ≤ᵐ[μ]
      (fun x => Real.log (mean μ) + (x - mean μ) / mean μ -
        (x - mean μ) ^ 2 / (2 * M ^ 2)) := by
    filter_upwards [hμ] with x hx
    exact SharpVariance.log_le_tangent_sub_quadratic hm hM hmeanlo hmeanhi hx.1 hx.2
  have havg_upper := integral_mono_ae hlog
    (integrable_tangent_sub_quadratic (μ := μ) M hid hsq) hpoint_upper
  rw [integral_tangent_sub_quadratic M hid hsq] at havg_upper
  have hpoint_lower : (fun x : ℝ => Real.log (mean μ) + (x - mean μ) / mean μ -
      (x - mean μ) ^ 2 / (2 * m ^ 2)) ≤ᵐ[μ] (fun x => Real.log x) := by
    filter_upwards [hμ] with x hx
    exact SharpVariance.tangent_sub_quadratic_le_log hm hM hmeanlo hmeanhi hx.1 hx.2
  have havg_lower := integral_mono_ae
    (integrable_tangent_sub_quadratic (μ := μ) m hid hsq) hlog hpoint_lower
  rw [integral_tangent_sub_quadratic m hid hsq] at havg_lower
  constructor
  · dsimp only [logGap]
    linarith
  · dsimp only [logGap]
    linarith

/-- Both unconditional variance bounds for an arbitrary probability measure with
positive bounded a.e. support. -/
theorem integral_log_gap_variance_bounds_of_ae {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    variance μ / (2 * M ^ 2) ≤ logGap μ ∧ logGap μ ≤ variance μ / (2 * m ^ 2) :=
  integral_log_gap_variance_bounds_of_integrable hm hM hμ
    (SharpMeasure.integrable_id_of_ae_mem_Icc hμ)
    (SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ)
    (integrable_sq_sub_mean_of_ae_mem_Icc hμ)

/-- The arbitrary-measure variance bounds in fully expanded integral notation. -/
theorem integral_log_gap_variance_bounds {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * M ^ 2) ≤
        Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ ∧
      Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) ≤
        (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * m ^ 2) := by
  simpa only [mean, variance, logGap] using
    (integral_log_gap_variance_bounds_of_ae (μ := μ) hm hM hμ)

/-- Mass-one support in `[m,M]` gives the same two variance bounds. -/
theorem integral_log_gap_variance_bounds_of_Icc_eq_one {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : μ (Set.Icc m M) = 1) :
    variance μ / (2 * M ^ 2) ≤ logGap μ ∧ logGap μ ≤ variance μ / (2 * m ^ 2) :=
  integral_log_gap_variance_bounds_of_ae hm hM
    (SharpMeasure.ae_mem_of_measure_eq_one measurableSet_Icc hμ)

omit [IsProbabilityMeasure μ] in
/-- A centered second moment is nonnegative. -/
theorem variance_nonneg : 0 ≤ variance μ := by
  apply integral_nonneg
  intro x
  exact sq_nonneg _

/-- Positive variance forces a strictly positive logarithmic Jensen gap. -/
theorem logGap_pos_of_variance_pos {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hv : 0 < variance μ) : 0 < logGap μ := by
  have hMpos : 0 < M := hm.trans hM
  have hden : 0 < 2 * M ^ 2 := by positivity
  exact (div_pos hv hden).trans_le
    (integral_log_gap_variance_bounds_of_ae hm hM hμ).1

/-- Zero centered second moment is equivalent to being a.e. equal to the mean. -/
theorem variance_eq_zero_iff_ae_eq_const {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    variance μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) := by
  have hsq : Integrable (fun x : ℝ => (x - mean μ) ^ 2) μ :=
    integrable_sq_sub_mean_of_ae_mem_Icc hμ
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

/-- The logarithmic Jensen gap vanishes exactly when the variance vanishes. -/
theorem logGap_eq_zero_iff_variance_eq_zero {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    logGap μ = 0 ↔ variance μ = 0 := by
  have hbounds := integral_log_gap_variance_bounds_of_ae (μ := μ) hm hM hμ
  have hvarnonneg : 0 ≤ variance μ := variance_nonneg
  constructor
  · intro hgap
    have hlower := hbounds.1
    rw [hgap] at hlower
    have hMpos : 0 < M := hm.trans hM
    have hden : 0 < 2 * M ^ 2 := by positivity
    have hle : variance μ ≤ 0 := by
      have h := (div_le_iff₀ hden).mp hlower
      simpa using h
    exact le_antisymm hle hvarnonneg
  · intro hv
    have hlower := hbounds.1
    have hupper := hbounds.2
    rw [hv] at hlower hupper
    simp only [zero_div] at hlower hupper
    exact le_antisymm hupper hlower

/-- Zero logarithmic Jensen gap, zero variance, and a.e. constancy coincide. -/
theorem logGap_eq_zero_iff_ae_eq_const {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    logGap μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) :=
  (logGap_eq_zero_iff_variance_eq_zero hm hM hμ).trans
    (variance_eq_zero_iff_ae_eq_const hμ)

/-- The equality characterization under the mass-one Icc support hypothesis. -/
theorem logGap_eq_zero_iff_ae_eq_const_of_Icc_eq_one {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : μ (Set.Icc m M) = 1) :
    logGap μ = 0 ↔ (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (mean μ) :=
  logGap_eq_zero_iff_ae_eq_const hm hM
    (SharpMeasure.ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- Positive variance gives a strictly positive gap, in expanded integral notation. -/
theorem integral_log_gap_pos_of_variance_pos {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hv : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ := by
  have h : 0 < logGap μ := logGap_pos_of_variance_pos hm hM hμ hv
  simpa only [mean, variance, logGap] using h

/-- Gap zero iff variance zero, in expanded integral notation. -/
theorem integral_log_gap_eq_zero_iff_variance_eq_zero {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) = 0 ↔
      (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 := by
  simpa only [mean, variance, logGap] using
    (logGap_eq_zero_iff_variance_eq_zero (μ := μ) hm hM hμ)

/-- Gap zero iff the identity is a.e. constant, in expanded integral notation. -/
theorem integral_log_gap_eq_zero_iff_ae_eq_const {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (Real.log (∫ x, x ∂μ) - ∫ x, Real.log x ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ y, y ∂μ) := by
  simpa only [mean, variance, logGap] using
    (logGap_eq_zero_iff_ae_eq_const (μ := μ) hm hM hμ)

/-- The additive level-I Jensen gap of the identity under a measure on `ℝ`. -/
noncomputable def levelGap (ζ : ℝ) (μ : Measure ℝ) : ℝ :=
  levelI ζ (mean μ) - ∫ x, levelI ζ x ∂μ

omit [IsProbabilityMeasure μ] in
/-- Level I is integrable whenever the natural logarithm is integrable. -/
theorem integrable_levelI (ζ : ℝ) (hlog : Integrable Real.log μ) :
    Integrable (fun x : ℝ => levelI ζ x) μ := by
  simpa only [Meas.levelI_eq_log_mul] using
    hlog.const_mul (1 / ζ / Real.log 2)

/-- Bounded positive a.e. support makes every level-I integrand integrable. -/
theorem integrable_levelI_of_ae_mem_Icc {m M : ℝ} (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (ζ : ℝ) :
    Integrable (fun x : ℝ => levelI ζ x) μ :=
  integrable_levelI ζ (SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ)

omit [IsProbabilityMeasure μ] in
/-- The arbitrary-measure level-I gap is the logarithmic gap times `levelScale ζ`. -/
theorem levelGap_eq_levelScale_mul (ζ : ℝ) :
    levelGap ζ μ = SharpStability.levelScale ζ * logGap μ := by
  simpa only [levelGap, mean, logGap, SharpStability.levelScale] using
    (SharpMeasure.integral_levelI_gap_eq (μ := μ) ζ)

/-- Unconditional additive level-I variance bounds for positive `ζ`. -/
theorem integral_levelI_variance_bounds_of_pos {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    variance μ / (2 * M ^ 2 * ζ * Real.log 2) ≤ levelGap ζ μ ∧
      levelGap ζ μ ≤ variance μ / (2 * m ^ 2 * ζ * Real.log 2) := by
  have h := integral_log_gap_variance_bounds_of_ae (μ := μ) hm hM hμ
  have hc : 0 ≤ SharpStability.levelScale ζ := (SharpStability.levelScale_pos hζ).le
  constructor
  · calc
      variance μ / (2 * M ^ 2 * ζ * Real.log 2) =
          SharpStability.levelScale ζ * (variance μ / (2 * M ^ 2)) := by
        simp only [SharpStability.levelScale]
        ring
      _ ≤ SharpStability.levelScale ζ * logGap μ := mul_le_mul_of_nonneg_left h.1 hc
      _ = levelGap ζ μ := (levelGap_eq_levelScale_mul ζ).symm
  · calc
      levelGap ζ μ = SharpStability.levelScale ζ * logGap μ := levelGap_eq_levelScale_mul ζ
      _ ≤ SharpStability.levelScale ζ * (variance μ / (2 * m ^ 2)) :=
        mul_le_mul_of_nonneg_left h.2 hc
      _ = variance μ / (2 * m ^ 2 * ζ * Real.log 2) := by
        simp only [SharpStability.levelScale]
        ring

/-- Unconditional additive level-I variance bounds for negative `ζ`; the two
ends interchange because the scale factor is negative. -/
theorem integral_levelI_variance_bounds_of_neg {m M ζ : ℝ}
    (hζ : ζ < 0) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    variance μ / (2 * m ^ 2 * ζ * Real.log 2) ≤ levelGap ζ μ ∧
      levelGap ζ μ ≤ variance μ / (2 * M ^ 2 * ζ * Real.log 2) := by
  have h := integral_log_gap_variance_bounds_of_ae (μ := μ) hm hM hμ
  have hc : SharpStability.levelScale ζ ≤ 0 := (SharpStability.levelScale_neg hζ).le
  constructor
  · calc
      variance μ / (2 * m ^ 2 * ζ * Real.log 2) =
          SharpStability.levelScale ζ * (variance μ / (2 * m ^ 2)) := by
        simp only [SharpStability.levelScale]
        ring
      _ ≤ SharpStability.levelScale ζ * logGap μ := mul_le_mul_of_nonpos_left h.2 hc
      _ = levelGap ζ μ := (levelGap_eq_levelScale_mul ζ).symm
  · calc
      levelGap ζ μ = SharpStability.levelScale ζ * logGap μ := levelGap_eq_levelScale_mul ζ
      _ ≤ SharpStability.levelScale ζ * (variance μ / (2 * M ^ 2)) :=
        mul_le_mul_of_nonpos_left h.1 hc
      _ = variance μ / (2 * M ^ 2 * ζ * Real.log 2) := by
        simp only [SharpStability.levelScale]
        ring

/-- For positive `ζ`, positive variance makes the additive level-I gap positive. -/
theorem levelGap_pos_of_variance_pos_of_pos {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hv : 0 < variance μ) :
    0 < levelGap ζ μ := by
  rw [levelGap_eq_levelScale_mul]
  exact mul_pos (SharpStability.levelScale_pos hζ)
    (logGap_pos_of_variance_pos hm hM hμ hv)

/-- For negative `ζ`, positive variance makes the additive level-I gap negative. -/
theorem levelGap_neg_of_variance_pos_of_neg {m M ζ : ℝ}
    (hζ : ζ < 0) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) (hv : 0 < variance μ) :
    levelGap ζ μ < 0 := by
  rw [levelGap_eq_levelScale_mul]
  exact mul_neg_of_neg_of_pos (SharpStability.levelScale_neg hζ)
    (logGap_pos_of_variance_pos hm hM hμ hv)

/-- Positive-`ζ` level-I bounds in fully expanded integral notation. -/
theorem integral_levelI_variance_bounds_of_pos_expanded {m M ζ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * M ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ ∧
      levelI ζ (∫ x, x ∂μ) - (∫ x, levelI ζ x ∂μ) ≤
        (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * m ^ 2 * ζ * Real.log 2) := by
  simpa only [mean, variance, levelGap] using
    (integral_levelI_variance_bounds_of_pos (μ := μ) hζ hm hM hμ)

/-- Negative-`ζ` level-I bounds in fully expanded integral notation. -/
theorem integral_levelI_variance_bounds_of_neg_expanded {m M ζ : ℝ}
    (hζ : ζ < 0) (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * m ^ 2 * ζ * Real.log 2) ≤
        levelI ζ (∫ x, x ∂μ) - ∫ x, levelI ζ x ∂μ ∧
      levelI ζ (∫ x, x ∂μ) - (∫ x, levelI ζ x ∂μ) ≤
        (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) / (2 * M ^ 2 * ζ * Real.log 2) := by
  simpa only [mean, variance, levelGap] using
    (integral_levelI_variance_bounds_of_neg (μ := μ) hζ hm hM hμ)

/-- The mean of a two-point Dirac mixture. -/
theorem mean_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    mean (SharpMeasure.diracMixture m M q) = (1 - q) * m + q * M :=
  SharpMeasure.integral_id_diracMixture hq0 hq1

/-- The centered second moment of a two-point Dirac mixture. -/
theorem variance_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    variance (SharpMeasure.diracMixture m M q) = q * (1 - q) * (M - m) ^ 2 := by
  unfold variance
  rw [mean_diracMixture hq0 hq1]
  rw [SharpMeasure.integral_diracMixture hq0 hq1]
  ring

/-- The logarithmic Jensen gap of a two-point Dirac mixture. -/
theorem logGap_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    logGap (SharpMeasure.diracMixture m M q) =
      Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) := by
  unfold logGap
  rw [mean_diracMixture hq0 hq1, SharpMeasure.integral_log_diracMixture hq0 hq1]

/-- Mean of the equal-weight two-point example. -/
theorem mean_equalDiracMixture {m M : ℝ} :
    mean (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) = (m + M) / 2 := by
  rw [mean_diracMixture (m := m) (M := M) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)]
  ring

/-- Variance of the equal-weight two-point example. -/
theorem variance_equalDiracMixture {m M : ℝ} :
    variance (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) = (M - m) ^ 2 / 4 := by
  rw [variance_diracMixture (m := m) (M := M) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)]
  ring

/-- Logarithmic gap of the equal-weight two-point example. -/
theorem logGap_equalDiracMixture {m M : ℝ} :
    logGap (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) =
      Real.log ((m + M) / 2) - (Real.log m + Real.log M) / 2 := by
  rw [logGap_diracMixture (m := m) (M := M) (q := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)]
  have hmean : (1 - (1 / 2 : ℝ)) * m + (1 / 2 : ℝ) * M = (m + M) / 2 := by
    ring
  have hlog : (1 - (1 / 2 : ℝ)) * Real.log m + (1 / 2 : ℝ) * Real.log M =
      (Real.log m + Real.log M) / 2 := by
    ring
  rw [hmean, hlog]

/-- All probability, support, and integrability hypotheses for a two-point Dirac
mixture with weights in `[0,1]`. -/
theorem diracMixture_hypotheses {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (SharpMeasure.diracMixture m M q) ∧
      SharpMeasure.diracMixture m M q (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x) (SharpMeasure.diracMixture m M q) ∧
      Integrable Real.log (SharpMeasure.diracMixture m M q) ∧
      Integrable (fun x : ℝ => (x - mean (SharpMeasure.diracMixture m M q)) ^ 2)
        (SharpMeasure.diracMixture m M q) := by
  let : IsProbabilityMeasure (SharpMeasure.diracMixture m M q) :=
    SharpMeasure.isProbabilityMeasure_diracMixture hq0 hq1
  have hae : ∀ᵐ x ∂SharpMeasure.diracMixture m M q, x ∈ Set.Icc m M :=
    SharpMeasure.ae_diracMixture_mem_Icc hM
  exact ⟨inferInstance, SharpMeasure.diracMixture_Icc_eq_one hq0 hq1 hM,
    SharpMeasure.integrable_id_of_ae_mem_Icc hae,
    SharpMeasure.integrable_log_of_ae_mem_Icc hm hae,
    integrable_sq_sub_mean_of_ae_mem_Icc hae⟩

/-- The arbitrary-measure variance bounds specialized to any two-point Dirac mixture. -/
theorem diracMixture_variance_bounds {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    variance (SharpMeasure.diracMixture m M q) / (2 * M ^ 2) ≤
        logGap (SharpMeasure.diracMixture m M q) ∧
      logGap (SharpMeasure.diracMixture m M q) ≤
        variance (SharpMeasure.diracMixture m M q) / (2 * m ^ 2) := by
  let : IsProbabilityMeasure (SharpMeasure.diracMixture m M q) :=
    SharpMeasure.isProbabilityMeasure_diracMixture hq0 hq1
  exact integral_log_gap_variance_bounds_of_Icc_eq_one hm hM
    (SharpMeasure.diracMixture_Icc_eq_one hq0 hq1 hM)

/-- Hypothesis package for the equal-weight example. -/
theorem equalDiracMixture_hypotheses {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
      SharpMeasure.diracMixture m M (1 / 2 : ℝ) (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x) (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
      Integrable Real.log (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
      Integrable (fun x : ℝ =>
        (x - mean (SharpMeasure.diracMixture m M (1 / 2 : ℝ))) ^ 2)
        (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) :=
  diracMixture_hypotheses hm hM (by norm_num) (by norm_num)

/-- The equal-weight example satisfies the arbitrary-measure variance bounds. -/
theorem equalDiracMixture_variance_bounds {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    variance (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) / (2 * M ^ 2) ≤
        logGap (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
      logGap (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ≤
        variance (SharpMeasure.diracMixture m M (1 / 2 : ℝ)) / (2 * m ^ 2) :=
  diracMixture_variance_bounds hm hM (by norm_num) (by norm_num)

/-- Hypothesis package for the canonical optimal-weight example. -/
theorem optimalDiracMixture_hypotheses {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure
        (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M) (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x)
        (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Integrable Real.log
        (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Integrable (fun x : ℝ => (x - mean
        (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M))) ^ 2)
        (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) :=
  diracMixture_hypotheses hm hM (SharpTwoPoint.optimalWeight_nonneg hm hM)
    (SharpTwoPoint.optimalWeight_le_one hm hM)

/-- Variance of the canonical optimal-weight example. -/
theorem variance_optimalDiracMixture {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    variance (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) =
      SharpTwoPoint.optimalWeight m M * (1 - SharpTwoPoint.optimalWeight m M) *
        (M - m) ^ 2 :=
  variance_diracMixture (SharpTwoPoint.optimalWeight_nonneg hm hM)
    (SharpTwoPoint.optimalWeight_le_one hm hM)

/-- The canonical optimal-weight example has the already-established optimal log gap. -/
theorem logGap_optimalDiracMixture {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    logGap (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) =
      SharpTwoPoint.optimalLogGap m M :=
  SharpMeasure.integral_log_gap_diracMixture_optimalWeight hm hM

/-- The canonical optimal-weight example satisfies the variance bounds. -/
theorem optimalDiracMixture_variance_bounds {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    variance (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) /
        (2 * M ^ 2) ≤
      logGap (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
    logGap (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ≤
      variance (SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) /
        (2 * m ^ 2) :=
  diracMixture_variance_bounds hm hM (SharpTwoPoint.optimalWeight_nonneg hm hM)
    (SharpTwoPoint.optimalWeight_le_one hm hM)

/-- At the degenerate weight `q = 0`, both variance bounds are equalities `0 = 0`.
This is only the one-point boundary case, not a nondegenerate sharpness claim for
either constant. -/
theorem diracMixture_zero_attains_variance_bounds {m M : ℝ} :
    variance (SharpMeasure.diracMixture m M 0) / (2 * M ^ 2) =
        logGap (SharpMeasure.diracMixture m M 0) ∧
      logGap (SharpMeasure.diracMixture m M 0) =
        variance (SharpMeasure.diracMixture m M 0) / (2 * m ^ 2) := by
  have hq0 : 0 ≤ (0 : ℝ) := le_rfl
  have hq1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hv : variance (SharpMeasure.diracMixture m M 0) = 0 := by
    rw [variance_diracMixture hq0 hq1]
    ring
  have hg : logGap (SharpMeasure.diracMixture m M 0) = 0 := by
    rw [logGap_diracMixture hq0 hq1]
    simp
  rw [hv, hg]
  simp

end SafeAgents.SharpMeasureVariance

import Trial.Rules.RoughSharpJensenMeasureEquality
import Trial.Rules.RoughSharpJensenVariance
import Trial.Rules.RoughSharpJensenEquality

/-!
# Audit helpers for variance bounds over arbitrary probability measures

This file isolates the measure-theoretic equality case, the level-I scaling
step, and exact two-point computations.  It deliberately does not claim that
the quadratic variance constants are attained by a nondegenerate two-point law.
-/

namespace SafeAgents.SharpMeasureVarianceAudit

open MeasureTheory Set Function
open SafeAgents

variable {μ : Measure ℝ}

/-- The centered second moment is nonnegative, even without an integrability
hypothesis (Mathlib's totalized integral is zero for a nonintegrable function). -/
theorem integral_variance_nonneg (μ : Measure ℝ) :
    0 ≤ ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ :=
  integral_nonneg (fun x => sq_nonneg (x - (∫ y, y ∂μ)))

/-- Bounded a.e. support makes the centered second moment integrable. -/
theorem integrable_sq_sub_mean_of_ae_mem_Icc [IsProbabilityMeasure μ] {m M : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Integrable (fun x : ℝ => (x - (∫ y, y ∂μ)) ^ 2) μ := by
  have hid : Integrable (fun x : ℝ => x) μ :=
    SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hμ
  have hmean : (∫ y, y ∂μ) ∈ Set.Icc m M :=
    ⟨SafeAgents.SharpMeasure.lower_endpoint_le_integral_id hμ hid,
      SafeAgents.SharpMeasure.integral_id_le_upper_endpoint hμ hid⟩
  apply Integrable.of_bound (by fun_prop) ((M - m) ^ 2)
  filter_upwards [hμ] with x hx
  have hxa : |x - (∫ y, y ∂μ)| ≤ M - m := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hmean.1, hmean.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    (x - (∫ y, y ∂μ)) ^ 2 = |x - (∫ y, y ∂μ)| ^ 2 := (sq_abs _).symm
    _ ≤ (M - m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxa 2

/-- For an integrable centered second moment, zero variance is exactly
a.e. constancy at the integral mean. -/
theorem integral_sq_sub_mean_eq_zero_iff_ae_eq_const {a : ℝ}
    (hsq : Integrable (fun x : ℝ => (x - a) ^ 2) μ) :
    (∫ x, (x - a) ^ 2 ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ a := by
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x : ℝ => sq_nonneg (x - a)) hsq).mp hzero
    filter_upwards [hae] with x hx
    change (x - a) ^ 2 = 0 at hx
    change x = a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro hconst
    apply (integral_eq_zero_iff_of_nonneg
      (fun x : ℝ => sq_nonneg (x - a)) hsq).mpr
    filter_upwards [hconst] with x hx
    change x = a at hx
    change (x - a) ^ 2 = 0
    rw [hx]
    simp

/-- Zero variance characterizes a.e. constancy under bounded a.e. support. -/
theorem integral_variance_eq_zero_iff_ae_eq_const_of_ae [IsProbabilityMeasure μ]
    {m M : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ y, y ∂μ) :=
  integral_sq_sub_mean_eq_zero_iff_ae_eq_const
    (integrable_sq_sub_mean_of_ae_mem_Icc hμ)

/-- The logarithmic Jensen gap vanishes exactly when the variance vanishes.
This uses strict concavity for the gap equality case, not a quadratic bound. -/
theorem integral_log_gap_eq_zero_iff_variance_eq_zero_of_ae [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) = 0 ↔
      (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 :=
  (SafeAgents.SharpMeasureEquality.integral_log_gap_eq_zero_iff_of_ae hm hμ).trans
    (integral_variance_eq_zero_iff_ae_eq_const_of_ae hμ).symm

/-- Positive variance gives a strictly positive logarithmic Jensen gap, with
integrability derived from bounded positive a.e. support. -/
theorem integral_log_gap_pos_of_variance_pos_of_ae [IsProbabilityMeasure μ]
    {m M : ℝ} (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hvar : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) :=
  SafeAgents.SharpMeasureEquality.integral_log_gap_pos_of_integral_sq_sub_mean_pos
    hm hμ (SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hμ)
    (SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ) hvar

/-- Mass-one support in `[m,M]` gives integrability of the centered square. -/
theorem integrable_sq_sub_mean_of_Icc_eq_one [IsProbabilityMeasure μ] {m M : ℝ}
    (hμ : μ (Set.Icc m M) = 1) :
    Integrable (fun x : ℝ => (x - (∫ y, y ∂μ)) ^ 2) μ :=
  integrable_sq_sub_mean_of_ae_mem_Icc
    (SafeAgents.SharpMeasure.ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- Mass-one support version of the zero-variance/a.e.-constancy characterization. -/
theorem integral_variance_eq_zero_iff_ae_eq_const_of_Icc_eq_one
    [IsProbabilityMeasure μ] {m M : ℝ} (hμ : μ (Set.Icc m M) = 1) :
    (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (∫ y, y ∂μ) :=
  integral_variance_eq_zero_iff_ae_eq_const_of_ae
    (SafeAgents.SharpMeasure.ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- Mass-one support version of the gap-zero/variance-zero characterization. -/
theorem integral_log_gap_eq_zero_iff_variance_eq_zero_of_Icc_eq_one
    [IsProbabilityMeasure μ] {m M : ℝ} (hm : 0 < m)
    (hμ : μ (Set.Icc m M) = 1) :
    Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) = 0 ↔
      (∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) = 0 :=
  integral_log_gap_eq_zero_iff_variance_eq_zero_of_ae hm
    (SafeAgents.SharpMeasure.ae_mem_of_measure_eq_one measurableSet_Icc hμ)

/-- `levelI` is integrable on bounded positive a.e. support for every real `ζ`. -/
theorem integrable_levelI_of_ae_mem_Icc [IsProbabilityMeasure μ] {m M ζ : ℝ}
    (hm : 0 < m) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M) :
    Integrable (SafeAgents.levelI ζ) μ := by
  change Integrable (fun x : ℝ => SafeAgents.levelI ζ x) μ
  simpa only [SafeAgents.SharpStability.levelI_eq_levelScale_mul_log] using
    (SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hμ).const_mul
      (SafeAgents.SharpStability.levelScale ζ)

/-- Positive `ζ` preserves the two logarithmic variance bounds.  This theorem
isolates the scaling step; the two logarithmic bounds are explicit hypotheses. -/
theorem integral_levelI_variance_bounds_of_pos_of_log_bounds [IsProbabilityMeasure μ]
    {m M v ζ : ℝ} (hζ : 0 < ζ)
    (hlower : v / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ))
    (hupper : Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) ≤
      v / (2 * m ^ 2)) :
    v / (2 * M ^ 2 * ζ * Real.log 2) ≤
        SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) ∧
      SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) ≤
        v / (2 * m ^ 2 * ζ * Real.log 2) := by
  rw [SafeAgents.SharpMeasure.integral_levelI_gap_eq (μ := μ) ζ]
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)).le
  constructor
  · calc
      v / (2 * M ^ 2 * ζ * Real.log 2) =
          (1 / ζ / Real.log 2) * (v / (2 * M ^ 2)) := by ring
      _ ≤ (1 / ζ / Real.log 2) *
          (Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ)) :=
        mul_le_mul_of_nonneg_left hlower hc
  · calc
      (1 / ζ / Real.log 2) *
          (Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ)) ≤
        (1 / ζ / Real.log 2) * (v / (2 * m ^ 2)) :=
      mul_le_mul_of_nonneg_left hupper hc
      _ = v / (2 * m ^ 2 * ζ * Real.log 2) := by ring

/-- Negative `ζ` reverses the two logarithmic variance bounds.  In particular,
the `m²` denominator is on the lower side and the `M²` denominator on the upper
side; this sign reversal is essential. -/
theorem integral_levelI_variance_bounds_of_neg_of_log_bounds [IsProbabilityMeasure μ]
    {m M v ζ : ℝ} (hζ : ζ < 0)
    (hlower : v / (2 * M ^ 2) ≤
      Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ))
    (hupper : Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ) ≤
      v / (2 * m ^ 2)) :
    v / (2 * m ^ 2 * ζ * Real.log 2) ≤
        SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) ∧
      SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) ≤
        v / (2 * M ^ 2 * ζ * Real.log 2) := by
  rw [SafeAgents.SharpMeasure.integral_levelI_gap_eq (μ := μ) ζ]
  have hc : 1 / ζ / Real.log 2 ≤ 0 :=
    (div_neg_of_neg_of_pos (one_div_neg.mpr hζ) (Real.log_pos one_lt_two)).le
  constructor
  · calc
      v / (2 * m ^ 2 * ζ * Real.log 2) =
          (1 / ζ / Real.log 2) * (v / (2 * m ^ 2)) := by ring
      _ ≤ (1 / ζ / Real.log 2) *
          (Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ)) :=
        mul_le_mul_of_nonpos_left hupper hc
  · calc
      (1 / ζ / Real.log 2) *
          (Real.log (∫ x, x ∂μ) - (∫ x, Real.log x ∂μ)) ≤
        (1 / ζ / Real.log 2) * (v / (2 * M ^ 2)) :=
      mul_le_mul_of_nonpos_left hlower hc
      _ = v / (2 * M ^ 2 * ζ * Real.log 2) := by ring

/-- Positive variance makes the additive level-I gap strictly positive for
positive `ζ`, with support integrability derived automatically. -/
theorem integral_levelI_gap_pos_of_variance_pos_of_ae [IsProbabilityMeasure μ]
    {m M ζ : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hvar : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    0 < SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) := by
  rw [SafeAgents.SharpMeasure.integral_levelI_gap_eq (μ := μ) ζ]
  exact mul_pos (div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two))
    (integral_log_gap_pos_of_variance_pos_of_ae hm hμ hvar)

/-- Positive variance makes the additive level-I gap strictly negative for
negative `ζ`. -/
theorem integral_levelI_gap_neg_of_variance_pos_of_ae [IsProbabilityMeasure μ]
    {m M ζ : ℝ} (hζ : ζ < 0) (hm : 0 < m)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc m M)
    (hvar : 0 < ∫ x, (x - (∫ y, y ∂μ)) ^ 2 ∂μ) :
    SafeAgents.levelI ζ (∫ x, x ∂μ) - (∫ x, SafeAgents.levelI ζ x ∂μ) < 0 := by
  rw [SafeAgents.SharpMeasure.integral_levelI_gap_eq (μ := μ) ζ]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (one_div_neg.mpr hζ) (Real.log_pos one_lt_two))
    (integral_log_gap_pos_of_variance_pos_of_ae hm hμ hvar)

/-- The exact centered second moment of a two-Dirac probability measure. -/
theorem integral_variance_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ x, (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M q)) ^ 2
      ∂SafeAgents.SharpMeasure.diracMixture m M q) =
        q * (1 - q) * (M - m) ^ 2 := by
  rw [SafeAgents.SharpMeasure.integral_id_diracMixture hq0 hq1]
  rw [SafeAgents.SharpMeasure.integral_diracMixture hq0 hq1]
  ring

/-- The exact logarithmic Jensen gap of a two-Dirac probability measure. -/
theorem integral_log_gap_diracMixture {m M q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M q) -
        (∫ x, Real.log x ∂SafeAgents.SharpMeasure.diracMixture m M q) =
      SafeAgents.SharpStabilityTwoPoint.endpointGap m M q := by
  rw [SafeAgents.SharpMeasure.integral_id_diracMixture hq0 hq1,
    SafeAgents.SharpMeasure.integral_log_diracMixture hq0 hq1]
  rfl

/-- Mean of the equal-weight two-Dirac example. -/
theorem integral_id_diracMixture_one_half (m M : ℝ) :
    (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) =
      (m + M) / 2 := by
  rw [SafeAgents.SharpMeasure.integral_id_diracMixture
    (m := m) (M := M) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  ring

/-- Variance of the equal-weight two-Dirac example. -/
theorem integral_variance_diracMixture_one_half (m M : ℝ) :
    (∫ x, (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ))) ^ 2
      ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) =
        (M - m) ^ 2 / 4 := by
  rw [integral_variance_diracMixture
    (m := m) (M := M) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  ring

/-- Logarithmic gap of the equal-weight two-Dirac example. -/
theorem integral_log_gap_diracMixture_one_half (m M : ℝ) :
    Real.log (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) -
        (∫ x, Real.log x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) =
      Real.log ((m + M) / 2) - (Real.log m + Real.log M) / 2 := by
  rw [SafeAgents.SharpMeasure.integral_id_diracMixture
    (m := m) (M := M) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num),
    SafeAgents.SharpMeasure.integral_log_diracMixture
    (m := m) (M := M) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  have hmean : (1 - (1 / 2 : ℝ)) * m + (1 / 2 : ℝ) * M = (m + M) / 2 := by ring
  rw [hmean]
  ring

/-- All probability, support, and integrability hypotheses for the equal-weight
example. -/
theorem diracMixture_one_half_spec {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
    SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ) (Set.Icc m M) = 1 ∧
    Integrable (fun x : ℝ => x)
      (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
    Integrable Real.log (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) ∧
    Integrable
      (fun x : ℝ => (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ))) ^ 2)
      (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) := by
  letI : IsProbabilityMeasure (SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) :=
    SafeAgents.SharpMeasure.isProbabilityMeasure_diracMixture (by norm_num) (by norm_num)
  have hae : ∀ᵐ x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ),
      x ∈ Set.Icc m M :=
    SafeAgents.SharpMeasure.ae_diracMixture_mem_Icc hM
  exact ⟨inferInstance,
    SafeAgents.SharpMeasure.diracMixture_Icc_eq_one (by norm_num) (by norm_num) hM,
    SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hae,
    SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hae,
    integrable_sq_sub_mean_of_ae_mem_Icc hae⟩

/-- The equal-weight example has positive variance when `m < M`. -/
theorem integral_variance_diracMixture_one_half_pos {m M : ℝ} (hM : m < M) :
    0 < ∫ x, (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ))) ^ 2
      ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ) := by
  rw [integral_variance_diracMixture_one_half]
  have : 0 < M - m := sub_pos.mpr hM
  positivity

/-- The equal-weight example has positive logarithmic gap when `0 < m < M`. -/
theorem integral_log_gap_diracMixture_one_half_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < Real.log (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) -
      (∫ x, Real.log x ∂SafeAgents.SharpMeasure.diracMixture m M (1 / 2 : ℝ)) := by
  rw [integral_log_gap_diracMixture
    (m := m) (M := M) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  exact SafeAgents.SharpStabilityTwoPoint.endpointGap_pos hm hM (by norm_num) (by norm_num)

/-- The canonical optimal-weight Dirac mixture: all support/integrability
hypotheses, its exact variance, and its exact (universal-bound-attaining) gap.
This is not a claim that either quadratic variance constant is attained. -/
theorem optimalDiracMixture_variance_spec {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    IsProbabilityMeasure
        (SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)
        (Set.Icc m M) = 1 ∧
      Integrable (fun x : ℝ => x)
        (SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Integrable Real.log
        (SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      Integrable
        (fun x : ℝ => (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M
          (SharpTwoPoint.optimalWeight m M))) ^ 2)
        (SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
      (∫ x, (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M
          (SharpTwoPoint.optimalWeight m M))) ^ 2
        ∂SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) =
        SharpTwoPoint.optimalWeight m M * (1 - SharpTwoPoint.optimalWeight m M) *
          (M - m) ^ 2 ∧
      Real.log (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M
          (SharpTwoPoint.optimalWeight m M)) -
        (∫ x, Real.log x ∂SafeAgents.SharpMeasure.diracMixture m M
          (SharpTwoPoint.optimalWeight m M)) =
        SharpTwoPoint.optimalLogGap m M := by
  have hq0 := SharpTwoPoint.optimalWeight_nonneg hm hM
  have hq1 := SharpTwoPoint.optimalWeight_le_one hm hM
  letI : IsProbabilityMeasure
      (SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) :=
    SafeAgents.SharpMeasure.isProbabilityMeasure_diracMixture hq0 hq1
  have hae : ∀ᵐ x ∂SafeAgents.SharpMeasure.diracMixture m M
      (SharpTwoPoint.optimalWeight m M), x ∈ Set.Icc m M :=
    SafeAgents.SharpMeasure.ae_diracMixture_mem_Icc hM
  exact ⟨inferInstance,
    SafeAgents.SharpMeasure.diracMixture_Icc_eq_one hq0 hq1 hM,
    SafeAgents.SharpMeasure.integrable_id_of_ae_mem_Icc hae,
    SafeAgents.SharpMeasure.integrable_log_of_ae_mem_Icc hm hae,
    integrable_sq_sub_mean_of_ae_mem_Icc hae,
    integral_variance_diracMixture hq0 hq1,
    SafeAgents.SharpMeasure.integral_log_gap_diracMixture_optimalWeight hm hM⟩

/-- The optimal-weight example is nondegenerate: both its exact variance and
its universal logarithmic gap are strictly positive. -/
theorem optimalDiracMixture_variance_and_gap_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    (0 < ∫ x, (x - (∫ y, y ∂SafeAgents.SharpMeasure.diracMixture m M
        (SharpTwoPoint.optimalWeight m M))) ^ 2
      ∂SafeAgents.SharpMeasure.diracMixture m M (SharpTwoPoint.optimalWeight m M)) ∧
    (0 < Real.log (∫ x, x ∂SafeAgents.SharpMeasure.diracMixture m M
        (SharpTwoPoint.optimalWeight m M)) -
      (∫ x, Real.log x ∂SafeAgents.SharpMeasure.diracMixture m M
        (SharpTwoPoint.optimalWeight m M))) := by
  have hq0 := SharpTwoPoint.optimalWeight_nonneg hm hM
  have hq1 := SharpTwoPoint.optimalWeight_le_one hm hM
  constructor
  · rw [integral_variance_diracMixture hq0 hq1]
    have hqpos := SafeAgents.SharpEquality.optimalWeight_pos hm hM
    have hq_lt := SafeAgents.SharpEquality.optimalWeight_lt_one hm hM
    have : 0 < 1 - SharpTwoPoint.optimalWeight m M := by linarith
    have : 0 < M - m := sub_pos.mpr hM
    positivity
  · rw [SafeAgents.SharpMeasure.integral_log_gap_diracMixture_optimalWeight hm hM]
    exact SafeAgents.SharpEquality.optimalLogGap_pos hm hM

end SafeAgents.SharpMeasureVarianceAudit

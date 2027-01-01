import Trial.Rules.RoughSharpJensenMeasureVariance
import Mathlib.Analysis.Calculus.Taylor

/-!
# Second-order Jensen gaps for arbitrary probability measures

The abstract result is proved by averaging the two quadratic supports obtained
from Taylor's theorem with Lagrange remainder.  Compact almost-everywhere support
supplies all the integrability hypotheses automatically.
-/

namespace SafeAgents.SharpCurvature

open MeasureTheory Set Function
open SafeAgents

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A function continuous on a compact interval is integrable for every finite
measure supported almost everywhere on that interval. -/
theorem integrable_of_continuousOn_of_ae_mem_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    Integrable f μ := by
  have hmeas : AEStronglyMeasurable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact hf.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Integrable.of_bound hmeas C
  filter_upwards [hμ] with x hx
  exact hC x hx

/-- The two second-order quadratic supports at a point of a compact interval.
Only ordinary differentiability at the center `c` is needed in addition to
`ContDiffOn ℝ 2`; in particular, the center may be an endpoint. -/
theorem quadratic_supports_of_contDiffOn {f : ℝ → ℝ} {a b A B c x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : DifferentiableAt ℝ f c) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b)
    (hcurv : ∀ y ∈ Icc a b,
      -A ≤ deriv (deriv f) y ∧ deriv (deriv f) y ≤ -B) :
    f c + deriv f c * (x - c) - A / 2 * (x - c) ^ 2 ≤ f x ∧
      f x ≤ f c + deriv f c * (x - c) - B / 2 * (x - c) ^ 2 := by
  by_cases hxx : x = c
  · subst x
    simp
  have hcx : c ≠ x := Ne.symm hxx
  have hsub : uIcc c x ⊆ Icc a b := uIcc_subset_Icc hc hx
  have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) f (uIcc c x) := by
    convert hf.mono hsub using 1 <;> norm_num
  obtain ⟨ξ, hξ, hEq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hcx hf'
  have htaylor : taylorWithinEval f 1 (uIcc c x) c x =
      f c + derivWithin f (uIcc c x) c * (x - c) := by
    rw [show 1 = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [iteratedDerivWithin_one]
    ring
  have hu : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_uIcc hcx
  have hderiv : derivWithin f (uIcc c x) c = deriv f c :=
    hfd.derivWithin (hu c left_mem_uIcc)
  rw [htaylor, hderiv] at hEq
  have hξIcc : ξ ∈ Icc a b := hsub (uIoo_subset_uIcc_self hξ)
  have hsecond : iteratedDeriv 2 f ξ = deriv (deriv f) ξ := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show 1 + 1 = 2 by rfl, hsecond] at hEq
  norm_num at hEq
  have hsq : 0 ≤ (x - c) ^ 2 := sq_nonneg _
  have hlow := mul_le_mul_of_nonneg_right (hcurv ξ hξIcc).1 hsq
  have hupp := mul_le_mul_of_nonneg_right (hcurv ξ hξIcc).2 hsq
  constructor <;> nlinarith

/-- **Abstract strong-concavity Jensen variance bounds**, with integrability
explicit.  No numerical ordering of `A` and `B` is needed for the two separate
inequalities. -/
theorem jensen_gap_variance_bounds_of_integrable {f : ℝ → ℝ} {a b A B : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hcurv : ∀ x ∈ Icc a b,
      -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hid : Integrable (fun x : ℝ => x) μ) (hfint : Integrable f μ)
    (hsq : Integrable (fun x : ℝ => (x - SharpMeasureVariance.mean μ) ^ 2) μ) :
    B / 2 * SharpMeasureVariance.variance μ ≤
        f (SharpMeasureVariance.mean μ) - ∫ x, f x ∂μ ∧
      f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) ≤
        A / 2 * SharpMeasureVariance.variance μ := by
  have hmeanlo : a ≤ SharpMeasureVariance.mean μ :=
    SharpMeasure.lower_endpoint_le_integral_id hμ hid
  have hmeanhi : SharpMeasureVariance.mean μ ≤ b :=
    SharpMeasure.integral_id_le_upper_endpoint hμ hid
  have hmean : SharpMeasureVariance.mean μ ∈ Icc a b := ⟨hmeanlo, hmeanhi⟩
  have hlin : Integrable
      (fun x : ℝ => deriv f (SharpMeasureVariance.mean μ) *
        (x - SharpMeasureVariance.mean μ)) μ :=
    (hid.sub (integrable_const (μ := μ) (SharpMeasureVariance.mean μ))).const_mul _
  have hquad (C : ℝ) : Integrable
      (fun x : ℝ => C * (x - SharpMeasureVariance.mean μ) ^ 2) μ :=
    hsq.const_mul C
  have hlower_int : Integrable (fun x : ℝ =>
      f (SharpMeasureVariance.mean μ) +
        deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        A / 2 * (x - SharpMeasureVariance.mean μ) ^ 2) μ :=
    ((integrable_const (μ := μ) _).add hlin).sub (hquad (A / 2))
  have hupper_int : Integrable (fun x : ℝ =>
      f (SharpMeasureVariance.mean μ) +
        deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        B / 2 * (x - SharpMeasureVariance.mean μ) ^ 2) μ :=
    ((integrable_const (μ := μ) _).add hlin).sub (hquad (B / 2))
  have hintegral (C : ℝ) :
      (∫ x, f (SharpMeasureVariance.mean μ) +
        deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        C * (x - SharpMeasureVariance.mean μ) ^ 2 ∂μ) =
        f (SharpMeasureVariance.mean μ) - C * SharpMeasureVariance.variance μ := by
    calc
      (∫ x, f (SharpMeasureVariance.mean μ) +
          deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
          C * (x - SharpMeasureVariance.mean μ) ^ 2 ∂μ) =
          (∫ x, f (SharpMeasureVariance.mean μ) +
            deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) ∂μ) -
            ∫ x, C * (x - SharpMeasureVariance.mean μ) ^ 2 ∂μ :=
        integral_sub ((integrable_const (μ := μ) _).add hlin) (hquad C)
      _ = f (SharpMeasureVariance.mean μ) - C * SharpMeasureVariance.variance μ := by
        rw [integral_add (integrable_const (μ := μ) _) hlin]
        rw [integral_const_mul, integral_const_mul]
        rw [SharpMeasureVariance.integral_sub_mean hid]
        simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero,
          SharpMeasureVariance.variance]
  have hpoint_lower : (fun x : ℝ =>
      f (SharpMeasureVariance.mean μ) +
        deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        A / 2 * (x - SharpMeasureVariance.mean μ) ^ 2) ≤ᵐ[μ] f := by
    filter_upwards [hμ] with x hx
    exact (quadratic_supports_of_contDiffOn hf (hfd _ hmean) hmean hx hcurv).1
  have hpoint_upper : (fun x => f x) ≤ᵐ[μ] (fun x : ℝ =>
      f (SharpMeasureVariance.mean μ) +
        deriv f (SharpMeasureVariance.mean μ) * (x - SharpMeasureVariance.mean μ) -
        B / 2 * (x - SharpMeasureVariance.mean μ) ^ 2) := by
    filter_upwards [hμ] with x hx
    exact (quadratic_supports_of_contDiffOn hf (hfd _ hmean) hmean hx hcurv).2
  have havg_lower := integral_mono_ae hlower_int hfint hpoint_lower
  have havg_upper := integral_mono_ae hfint hupper_int hpoint_upper
  rw [hintegral (A / 2)] at havg_lower
  rw [hintegral (B / 2)] at havg_upper
  constructor <;> linarith

/-- **Abstract strong-concavity Jensen variance bounds** with all integrability
 derived from bounded a.e. support and continuity on the interval. -/
theorem jensen_gap_variance_bounds_of_ae {f : ℝ → ℝ} {a b A B : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hcurv : ∀ x ∈ Icc a b,
      -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    B / 2 * SharpMeasureVariance.variance μ ≤
        f (SharpMeasureVariance.mean μ) - ∫ x, f x ∂μ ∧
      f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) ≤
        A / 2 * SharpMeasureVariance.variance μ :=
  jensen_gap_variance_bounds_of_integrable hf hfd hcurv hμ
    (SharpMeasure.integrable_id_of_ae_mem_Icc hμ)
    (integrable_of_continuousOn_of_ae_mem_Icc hf.continuousOn hμ)
    (SharpMeasureVariance.integrable_sq_sub_mean_of_ae_mem_Icc hμ)

/-- The second derivative of the natural logarithm, including Mathlib's junk
value at zero. -/
theorem deriv_deriv_log (x : ℝ) : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  rw [Real.deriv_log']
  exact congrFun (deriv_inv' (𝕜 := ℝ)) x

/-- On a positive compact interval, the second derivative of `log` lies between
`-1 / m²` and `-1 / M²`. -/
theorem log_curvature_bounds {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hx : x ∈ Icc m M) :
    -(1 / m ^ 2) ≤ deriv (deriv Real.log) x ∧
      deriv (deriv Real.log) x ≤ -(1 / M ^ 2) := by
  have hxpos : 0 < x := hm.trans_le hx.1
  have hMpos : 0 < M := hm.trans hM
  rw [deriv_deriv_log]
  have hsq_m : m ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, hxpos]
  have hsq_x : x ^ 2 ≤ M ^ 2 := by nlinarith [hx.2, hMpos]
  have hi_m : (x ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_m
  have hi_M : (M ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_x
  constructor
  · rw [one_div]
    linarith
  · rw [one_div]
    linarith

/-- **Logarithmic specialization of the abstract curvature theorem.**  This is
exactly the conclusion of
`SafeAgents.SharpMeasureVariance.integral_log_gap_variance_bounds_of_ae`, now
obtained from the second-order theorem rather than from log-specific supports. -/
theorem logGap_variance_bounds_of_ae {m M : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc m M) :
    SharpMeasureVariance.variance μ / (2 * M ^ 2) ≤
        SharpMeasureVariance.logGap μ ∧
      SharpMeasureVariance.logGap μ ≤
        SharpMeasureVariance.variance μ / (2 * m ^ 2) := by
  have hf : ContDiffOn ℝ 2 Real.log (Icc m M) := by
    apply Real.contDiffOn_log.mono
    intro x hx
    exact (hm.trans_le hx.1).ne'
  have hfd : ∀ x ∈ Icc m M, DifferentiableAt ℝ Real.log x := by
    intro x hx
    exact Real.differentiableAt_log (hm.trans_le hx.1).ne'
  have h := jensen_gap_variance_bounds_of_ae (μ := μ) (f := Real.log)
    (a := m) (b := M) (A := 1 / m ^ 2) (B := 1 / M ^ 2) hf hfd
    (fun _ hx => log_curvature_bounds hm hM hx) hμ
  have hMpos : 0 < M := hm.trans hM
  dsimp only [SharpMeasureVariance.logGap]
  constructor
  · calc
      SharpMeasureVariance.variance μ / (2 * M ^ 2) =
          (1 / M ^ 2) / 2 * SharpMeasureVariance.variance μ := by
        field_simp [hMpos.ne']
        <;> ring
      _ ≤ Real.log (SharpMeasureVariance.mean μ) - ∫ x, Real.log x ∂μ := h.1
  · calc
      Real.log (SharpMeasureVariance.mean μ) - (∫ x, Real.log x ∂μ) ≤
          (1 / m ^ 2) / 2 * SharpMeasureVariance.variance μ := h.2
      _ = SharpMeasureVariance.variance μ / (2 * m ^ 2) := by
        field_simp [hm.ne']
        <;> ring

/-- If the lower curvature constant is strictly positive, the Jensen gap is
positive whenever the variance is positive. -/
theorem jensen_gap_pos_of_variance_pos {f : ℝ → ℝ} {a b A B : ℝ}
    (hB : 0 < B) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hcurv : ∀ x ∈ Icc a b,
      -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hv : 0 < SharpMeasureVariance.variance μ) :
    0 < f (SharpMeasureVariance.mean μ) - ∫ x, f x ∂μ := by
  have h := jensen_gap_variance_bounds_of_ae (μ := μ) hf hfd hcurv hμ
  have hpos : 0 < B / 2 * SharpMeasureVariance.variance μ :=
    mul_pos (by positivity) hv
  exact hpos.trans_le h.1

/-- Under strict lower strong concavity (`B > 0`), zero Jensen gap is equivalent
to zero variance, and hence to the identity being a.e. constant at its mean.
This is the arbitrary-measure Dirac equality case. -/
theorem jensen_gap_eq_zero_iff_ae_eq_const_of_pos {f : ℝ → ℝ} {a b A B : ℝ}
    (hB : 0 < B) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hfd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hcurv : ∀ x ∈ Icc a b,
      -A ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ -B)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    f (SharpMeasureVariance.mean μ) - (∫ x, f x ∂μ) = 0 ↔
      (fun x : ℝ => x) =ᵐ[μ] Function.const ℝ (SharpMeasureVariance.mean μ) := by
  rw [← SharpMeasureVariance.variance_eq_zero_iff_ae_eq_const hμ]
  have h := jensen_gap_variance_bounds_of_ae (μ := μ) hf hfd hcurv hμ
  have hvarnonneg : 0 ≤ SharpMeasureVariance.variance μ :=
    SharpMeasureVariance.variance_nonneg
  constructor
  · intro hgap
    have hlow := h.1
    rw [hgap] at hlow
    have hcoef : 0 < B / 2 := by positivity
    have hvarle : SharpMeasureVariance.variance μ ≤ 0 := by
      by_contra hnn
      have hv : 0 < SharpMeasureVariance.variance μ := lt_of_not_ge hnn
      have hpos : 0 < (B / 2) * SharpMeasureVariance.variance μ := mul_pos hcoef hv
      linarith
    exact le_antisymm hvarle hvarnonneg
  · intro hv
    have hlow := h.1
    have hupp := h.2
    rw [hv] at hlow hupp
    simp only [mul_zero] at hlow hupp
    exact le_antisymm hupp hlow

end SafeAgents.SharpCurvature

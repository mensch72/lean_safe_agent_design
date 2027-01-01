import Trial.Rules.RoughSharpJensenTwoPointStability
import Mathlib.Analysis.Calculus.LHopital

/-!
# Exact ratio and small-spread asymptotics for endpoint laws

The logarithmic gap of a two-point endpoint law is invariant under a common
positive rescaling of the endpoints, while its variance scales quadratically.
This file also proves the sharp small-spread limit of the gap/variance ratio.
-/

namespace SafeAgents.SharpEndpointRatio

open Filter Set
open scoped Topology
open SafeAgents.SharpStabilityTwoPoint

noncomputable section

/-- The endpoint mean is homogeneous of degree one. -/
theorem endpointMean_scale (c m M q : ℝ) :
    endpointMean (c * m) (c * M) q = c * endpointMean m M q := by
  simp only [endpointMean]
  ring

/-- A common positive rescaling of both endpoints leaves the logarithmic gap
unchanged. -/
theorem endpointGap_scale {c m M q : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : m < M) (hq : 0 ≤ q) :
    endpointGap (c * m) (c * M) q = endpointGap m M q := by
  have hMpos : 0 < M := hm.trans hM
  have hmean : 0 < endpointMean m M q := endpointMean_pos hm hM hq
  simp only [endpointGap]
  rw [show endpointMean (c * m) (c * M) q = c * endpointMean m M q from
    endpointMean_scale c m M q]
  rw [Real.log_mul hc.ne' hmean.ne', Real.log_mul hc.ne' hm.ne',
    Real.log_mul hc.ne' hMpos.ne']
  ring

/-- The endpoint variance is homogeneous of degree two. -/
theorem endpointVariance_scale (c m M q : ℝ) :
    endpointVariance (c * m) (c * M) q = c ^ 2 * endpointVariance m M q := by
  simp only [endpointVariance]
  ring

/-- Derivative of the scale-free endpoint gap, wherever both logarithms are
defined. -/
theorem hasDerivAt_normalizedGap (q r : ℝ) (hqr : 1 + q * r ≠ 0) (hr : 1 + r ≠ 0) :
    HasDerivAt (normalizedGap q) (q / (1 + q * r) - q / (1 + r)) r := by
  have h₁ : HasDerivAt (fun t : ℝ => 1 + q * t) q r := by
    have h := (hasDerivAt_const_mul (x := r) q).const_add 1
    convert h using 1 <;> simp [add_comm]
  have h₂ : HasDerivAt (fun t : ℝ => 1 + t) 1 r := by
    simpa [add_comm] using (hasDerivAt_id r).const_add 1
  have h₂q := (h₂.log hr).const_mul q
  convert (h₁.log hqr).sub h₂q using 1
  · ext t
    simp [normalizedGap]
  · ring

/-- The sharp small-spread asymptotic of the normalized endpoint gap.  The
first derivative vanishes at zero, and one l'Hôpital step followed by an
algebraic cancellation gives the second-order coefficient. -/
theorem tendsto_normalizedGap_div_sq {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun r : ℝ => normalizedGap q r / r ^ 2) (𝓝[>] 0)
      (𝓝 (q * (1 - q) / 2)) := by
  let f' : ℝ → ℝ := fun r => q / (1 + q * r) - q / (1 + r)
  have hff' : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (normalizedGap q) (f' r) r := by
    intro r hr
    apply hasDerivAt_normalizedGap
    · have hrpos : 0 < r := hr.1
      have hqrnon : 0 ≤ q * r := mul_nonneg hq hrpos.le
      have : 0 < 1 + q * r := by linarith
      exact this.ne'
    · have : 0 < 1 + r := by linarith [hr.1]
      exact this.ne'
  have hgg' : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    intro r _
    simpa using (hasDerivAt_pow 2 r)
  have hg' : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r ≠ 0 := by
    intro r hr
    exact mul_ne_zero (by norm_num) hr.1.ne'
  have hderiv0 : HasDerivAt (normalizedGap q) 0 0 := by
    convert hasDerivAt_normalizedGap q 0 (by norm_num) (by norm_num) using 1 <;> norm_num
  have hfa : Tendsto (normalizedGap q) (𝓝[>] 0) (𝓝 0) := by
    have h := hderiv0.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [normalizedGap] using h
  have hga : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ 2) (0 : ℝ) := by fun_prop
    have h := hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have hdiv : Tendsto (fun r => f' r / (2 * r)) (𝓝[>] 0)
      (𝓝 (q * (1 - q) / 2)) := by
    have heq : (fun r => f' r / (2 * r)) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => q * (1 - q) / (2 * (1 + q * r) * (1 + r))) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrpos : 0 < r := hr
      have hqr : 1 + q * r ≠ 0 := by positivity
      have hr1 : 1 + r ≠ 0 := by positivity
      dsimp [f']
      field_simp [hrpos.ne', hqr, hr1]
      ring
    rw [tendsto_congr' heq]
    have hcont : ContinuousAt
        (fun r : ℝ => q * (1 - q) / (2 * (1 + q * r) * (1 + r))) 0 := by
      have hnum : ContinuousAt (fun _ : ℝ => q * (1 - q)) 0 := continuousAt_const
      have hden : ContinuousAt (fun r : ℝ => 2 * (1 + q * r) * (1 + r)) 0 := by
        fun_prop
      apply ContinuousAt.div hnum hden
      norm_num
    have h := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  exact HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one hff' hgg' hg' hfa hga hdiv

/-- The exact endpoint gap/variance ratio in normalized small-spread
coordinates. -/
theorem endpointGap_div_endpointVariance_eq {m q r : ℝ} (hm : 0 < m)
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    endpointGap m (m * (1 + r)) q / endpointVariance m (m * (1 + r)) q =
      (normalizedGap q r / r ^ 2) / (q * (1 - q) * m ^ 2) := by
  have hM : m < m * (1 + r) := by
    nlinarith [mul_pos hm hr]
  rw [endpointGap_eq_normalized hm hM hq0.le]
  have hratio : (m * (1 + r) - m) / m = r := by
    field_simp [hm.ne']
    ring
  rw [hratio]
  have hspread : m * (1 + r) - m = m * r := by ring
  dsimp [endpointVariance]
  rw [hspread]
  field_simp [hm.ne', hr.ne', hq0.ne', (sub_pos.mpr hq1).ne']

/-- The sharp small-spread limit of the endpoint gap/variance ratio.  For a
fixed lower endpoint and nondegenerate weight, it is `1 / (2 * m^2)`. -/
theorem tendsto_endpointGap_div_endpointVariance {m q : ℝ} (hm : 0 < m)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto
      (fun r : ℝ => endpointGap m (m * (1 + r)) q /
        endpointVariance m (m * (1 + r)) q) (𝓝[>] 0)
      (𝓝 (1 / (2 * m ^ 2))) := by
  have hnorm := (tendsto_normalizedGap_div_sq (q := q) hq0.le).div_const
    (q * (1 - q) * m ^ 2)
  have hcoeff : (q * (1 - q) / 2) / (q * (1 - q) * m ^ 2) =
      1 / (2 * m ^ 2) := by
    field_simp [hm.ne', hq0.ne', (sub_pos.mpr hq1).ne']
  rw [hcoeff] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (endpointGap_div_endpointVariance_eq hm hq0 hq1 hr).symm

/-- Under a common positive rescaling, the endpoint gap/variance ratio scales
by the inverse square of the scale factor. -/
theorem endpointGap_div_endpointVariance_scale {c m M q : ℝ} (hc : 0 < c)
    (hm : 0 < m) (hM : m < M) (hq0 : 0 < q) (hq1 : q < 1) :
    endpointGap (c * m) (c * M) q / endpointVariance (c * m) (c * M) q =
      (c ^ 2)⁻¹ * (endpointGap m M q / endpointVariance m M q) := by
  rw [endpointGap_scale hc hm hM hq0.le, endpointVariance_scale]
  have hv : endpointVariance m M q ≠ 0 := (endpointVariance_pos hM hq0 hq1).ne'
  field_simp [hc.ne', hv]

end

end SafeAgents.SharpEndpointRatio

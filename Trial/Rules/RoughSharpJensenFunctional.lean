import Trial.Rules.RoughSharpJensenRatio

/-!
# Scaling, secant monotonicity, and the removable ratio singularity

These lemmas concern the two-point gap functional itself.  In particular, the
ratio formulas have a removable singularity at `r = 1`; Lean's totalized division
nevertheless gives the defined value `ratioOptimalLogGap 1 = -1`.
-/

namespace SafeAgents.SharpFunctional

open Filter SafeAgents SafeAgents.SharpTwoPoint SafeAgents.SharpRatio
open scoped Topology

/-- The logarithmic mean is homogeneous of degree one. -/
theorem logarithmicMean_mul_left {m M c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    logarithmicMean (c * m) (c * M) = c * logarithmicMean m M := by
  have hratio : c * M / (c * m) = M / m := by
    field_simp [hc.ne', hm.ne']
  simp only [logarithmicMean]
  rw [hratio]
  ring

/-- The dimensionless gap parameter is invariant under positive scaling. -/
theorem gapParameter_mul_left {m M c : ℝ} (hm : 0 < m) (hM : m < M) (hc : 0 < c) :
    gapParameter (c * m) (c * M) = gapParameter m M := by
  simp only [gapParameter]
  rw [logarithmicMean_mul_left hm hc]
  field_simp [hc.ne', (logarithmicMean_pos hm hM).ne']

/-- The canonical optimizing weight is invariant under positive scaling. -/
theorem optimalWeight_mul_left {m M c : ℝ} (hm : 0 < m) (hM : m < M) (hc : 0 < c) :
    optimalWeight (c * m) (c * M) = optimalWeight m M := by
  simp only [optimalWeight]
  rw [logarithmicMean_mul_left hm hc]
  field_simp [hc.ne', (sub_pos.mpr hM).ne']

/-- The logarithmic mean is unchanged by swapping its endpoints. -/
theorem logarithmicMean_swap {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    logarithmicMean M m = logarithmicMean m M := by
  have hM0 : 0 < M := hm.trans hM
  have hlog : Real.log (m / M) = -Real.log (M / m) := by
    rw [Real.log_div hm.ne' hM0.ne', Real.log_div hM0.ne' hm.ne']
    ring
  simp only [logarithmicMean]
  rw [hlog]
  field_simp [(log_ratio_pos hm hM).ne'] ; ring

/-- Swapping endpoints multiplies the gap parameter by the endpoint ratio. -/
theorem gapParameter_swap_eq_mul {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    gapParameter M m = (M / m) * gapParameter m M := by
  simp only [gapParameter]
  rw [logarithmicMean_swap hm hM]
  field_simp [hm.ne', (logarithmicMean_pos hm hM).ne']

/-- The two endpoint-ordered gap parameters differ by `log (M / m)`. -/
theorem gapParameter_swap_sub {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    gapParameter M m - gapParameter m M = Real.log (M / m) := by
  simp only [gapParameter]
  rw [logarithmicMean_swap hm hM, ← sub_div]
  apply (div_eq_iff (logarithmicMean_pos hm hM).ne').2
  simpa [mul_comm] using sub_eq_logarithmicMean_mul_log_ratio hm hM

/-- The sharp natural-log gap is symmetric in its two endpoints, including the
reversed-order use of the totalized definition. -/
theorem optimalLogGap_swap {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalLogGap M m = optimalLogGap m M := by
  have hM0 : 0 < M := hm.trans hM
  have ht := gapParameter_pos hm hM
  have hfactor := gapParameter_swap_eq_mul hm hM
  have hlog : Real.log (gapParameter M m) =
      Real.log (M / m) + Real.log (gapParameter m M) := by
    rw [hfactor, Real.log_mul (div_pos hM0 hm).ne' ht.ne']
  have hsub := gapParameter_swap_sub hm hM
  simp only [optimalLogGap]
  linarith

/-- Swapping endpoints complements the canonical optimizing weight. -/
theorem optimalWeight_swap {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalWeight M m = 1 - optimalWeight m M := by
  simp only [optimalWeight]
  rw [logarithmicMean_swap hm hM]
  field_simp [sub_ne_zero.mpr hM.ne, sub_ne_zero.mpr hM.ne'] ; ring

/-- The base-2 `levelI` drift constant inherits positive-scaling invariance. -/
theorem sharpLevelDrift_mul_left {ζ m M c : ℝ} (hm : 0 < m) (hM : m < M) (hc : 0 < c) :
    sharpLevelDrift ζ (c * m) (c * M) = sharpLevelDrift ζ m M := by
  simp only [sharpLevelDrift]
  rw [SharpRatio.optimalLogGap_mul_left hm hM hc]

/-- The base-2 `levelI` drift constant is symmetric in the endpoints for every `ζ`. -/
theorem sharpLevelDrift_swap {ζ m M : ℝ} (hm : 0 < m) (hM : m < M) :
    sharpLevelDrift ζ M m = sharpLevelDrift ζ m M := by
  simp only [sharpLevelDrift]
  rw [optimalLogGap_swap hm hM]

/-- Secants of `log` through `1` strictly decrease as the other endpoint grows. -/
theorem ratioGapParameter_strictAnti {r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ratioGapParameter s < ratioGapParameter r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs : 1 < s := hr.trans hrs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have h := strictConcaveOn_log_Ioi.secant_strict_mono
    (a := (1 : ℝ)) (x := r) (y := s)
    (by norm_num) hr0 hs0 hr.ne' hs.ne' hrs
  simpa [ratioGapParameter] using h

/-- Bundle strict decrease of the ratio parameter on `(1, ∞)`. -/
theorem strictAntiOn_ratioGapParameter :
    StrictAntiOn ratioGapParameter (Set.Ioi 1) := by
  intro r hr s _ hrs
  exact ratioGapParameter_strictAnti hr hrs

/-- Derivative of the scale-free gap parameter away from its removable singularity. -/
theorem hasDerivAt_ratioGapParameter {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun x : ℝ => ratioGapParameter x)
      ((r⁻¹ * (r - 1) - Real.log r) / (r - 1) ^ 2) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  simpa [ratioGapParameter] using
    (Real.hasDerivAt_log hr0.ne').fun_div
      ((hasDerivAt_id r).sub_const 1) (sub_ne_zero.mpr hr.ne')

/-- The derivative at `1` of `log` is exactly the punctured limit of the ratio parameter. -/
theorem tendsto_ratioGapParameter_nhdsNE_one :
    Tendsto ratioGapParameter (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
  have hfun : ratioGapParameter = slope Real.log 1 := by
    rw [slope_fun_def_field]
    funext r
    simp [ratioGapParameter]
  rw [hfun]
  simpa using (Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero).tendsto_slope

/-- Lean's totalized ratio parameter is zero at `r = 1`, not its limiting value one. -/
@[simp] theorem ratioGapParameter_one : ratioGapParameter 1 = 0 := by
  simp [ratioGapParameter]

/-- Lean's totalized sharp ratio gap at `r = 1` is `-1`, not its limiting value zero. -/
@[simp] theorem ratioOptimalLogGap_one : ratioOptimalLogGap 1 = -1 := by
  norm_num [ratioOptimalLogGap, ratioGapParameter, gapOfParameter]

/-- The sharp ratio gap tends to zero at the removable singularity `r = 1`. -/
theorem tendsto_ratioOptimalLogGap_nhdsNE_one :
    Tendsto ratioOptimalLogGap (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt gapOfParameter (1 : ℝ) := by
    unfold gapOfParameter
    exact (continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log one_ne_zero)
  have h := hcont.tendsto.comp tendsto_ratioGapParameter_nhdsNE_one
  change Tendsto (fun r : ℝ => gapOfParameter (ratioGapParameter r))
    (𝓝[≠] (1 : ℝ)) (𝓝 0)
  simpa [Function.comp_def, gapOfParameter] using h

/-- In particular, the sharp ratio gap tends to zero from the physically relevant side `r > 1`. -/
theorem tendsto_ratioOptimalLogGap_nhdsGT_one :
    Tendsto ratioOptimalLogGap (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  tendsto_ratioOptimalLogGap_nhdsNE_one.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))

end SafeAgents.SharpFunctional

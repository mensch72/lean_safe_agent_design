import Trial.Rules.RoughSharpJensenFixedMean

/-!
# Scalar lemmas for the sharp logarithmic chord bound

These lemmas isolate the optimization and equality arguments from the measure
theory.  In particular, equality in the universal two-point bound holds exactly
when the mean is the logarithmic mean.
-/

namespace SafeAgents.SharpMeasureScalar

open SafeAgents
open SafeAgents.SharpUniversal
open SafeAgents.SharpFixedMean

/-- The chord is the endpoint weighted average at `endpointWeight`. -/
theorem logChord_eq_weighted_endpoint (m M μ : ℝ) :
    logChord m M μ =
      (1 - endpointWeight m M μ) * Real.log m +
        endpointWeight m M μ * Real.log M :=
  rfl

/-- The chord gap is exactly the natural-log gap of the endpoint law with the
same prescribed mean. -/
theorem log_sub_logChord_eq_weighted {m M μ : ℝ} (hM : m < M) :
    Real.log μ - logChord m M μ =
      Real.log ((1 - endpointWeight m M μ) * m + endpointWeight m M μ * M) -
        ((1 - endpointWeight m M μ) * Real.log m +
          endpointWeight m M μ * Real.log M) := by
  rw [weighted_mean_endpointWeight hM]
  rfl

/-- The two definitions of the optimal endpoint weight agree. -/
theorem optimalWeight_eq_endpointWeight (m M : ℝ) :
    SharpTwoPoint.optimalWeight m M =
      endpointWeight m M (SharpTwoPoint.logarithmicMean m M) :=
  rfl

/-- The logarithmic mean is strictly greater than the smaller endpoint. -/
theorem lt_logarithmicMean {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    m < SharpTwoPoint.logarithmicMean m M := by
  have hMpos : 0 < M := hm.trans hM
  have hratio : M / m ≠ 1 := ne_of_gt ((one_lt_div hm).2 hM)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hMpos hm) hratio
  have hmul := mul_lt_mul_of_pos_left hlog hm
  have hbound : m * Real.log (M / m) < M - m := by
    calc
      m * Real.log (M / m) < m * (M / m - 1) := hmul
      _ = M - m := by field_simp [hm.ne']
  exact (lt_div_iff₀ (SharpTwoPoint.log_ratio_pos hm hM)).2 hbound

/-- The scale-free gap parameter lies strictly below one. -/
theorem gapParameter_lt_one {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.gapParameter m M < 1 := by
  dsimp [SharpTwoPoint.gapParameter]
  exact (div_lt_one (SharpTwoPoint.logarithmicMean_pos hm hM)).2
    (lt_logarithmicMean hm hM)

/-- The sharp universal constant is strictly positive for distinct positive
endpoints. -/
theorem optimalLogGap_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < SharpTwoPoint.optimalLogGap m M := by
  have ht := SharpTwoPoint.gapParameter_pos hm hM
  have ht1 := gapParameter_lt_one hm hM
  have hlog := Real.log_lt_sub_one_of_pos ht ht1.ne
  dsimp [SharpTwoPoint.optimalLogGap]
  linarith

/-- Away from the logarithmic mean, a two-point law has strictly smaller gap
than the universal optimizer. -/
theorem weighted_log_gap_lt_optimal_of_mean_ne {m M q : ℝ}
    (hm : 0 < m) (hM : m < M) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hne : (1 - q) * m + q * M ≠ SharpTwoPoint.logarithmicMean m M) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) <
      SharpTwoPoint.optimalLogGap m M := by
  have hx := SharpTwoPoint.logarithmicMean_pos hm hM
  have hqM : 0 ≤ q * (M - m) := mul_nonneg hq0 (sub_pos.mpr hM).le
  have hmean : m ≤ (1 - q) * m + q * M := by
    rw [show (1 - q) * m + q * M = m + q * (M - m) by ring]
    linarith
  have hmeanpos : 0 < (1 - q) * m + q * M := hm.trans_le hmean
  have hratio' : ((1 - q) * m + q * M) / SharpTwoPoint.logarithmicMean m M ≠ 1 :=
    fun h => hne ((div_eq_one_iff_eq hx.ne').1 h)
  have htangent := Real.log_lt_sub_one_of_pos
    (div_pos hmeanpos hx) hratio'
  rw [Real.log_div hmeanpos.ne' hx.ne'] at htangent
  have hdiv : ((1 - q) * m + q * M) / SharpTwoPoint.logarithmicMean m M =
      SharpTwoPoint.gapParameter m M + q * Real.log (M / m) := by
    rw [SharpTwoPoint.weighted_mean_eq_factor hm hM q]
    field_simp [hx.ne']
  have hchord : (1 - q) * Real.log m + q * Real.log M =
      Real.log m + q * Real.log (M / m) := by
    rw [SharpTwoPoint.log_ratio_eq hm hM]
    ring
  rw [hchord]
  dsimp only [SharpTwoPoint.optimalLogGap]
  have hlogt := SharpTwoPoint.log_gapParameter hm hM
  linarith

/-- Equality in the universal two-point bound characterizes the logarithmic
mean, not merely gives a sufficient condition for equality. -/
theorem weighted_log_gap_eq_optimal_iff {m M q : ℝ}
    (hm : 0 < m) (hM : m < M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) =
      SharpTwoPoint.optimalLogGap m M ↔
    (1 - q) * m + q * M = SharpTwoPoint.logarithmicMean m M := by
  constructor
  · intro heq
    by_contra hne
    have hlt := weighted_log_gap_lt_optimal_of_mean_ne hm hM hq0 hq1 hne
    linarith
  · exact SharpTwoPoint.weighted_log_gap_eq_optimal_of_mean hm hM

/-- Equality of two endpoint weighted means forces equality of their weights. -/
theorem weighted_mean_eq_weighted_mean_iff {m M q q' : ℝ} (hM : m < M) :
    (1 - q) * m + q * M = (1 - q') * m + q' * M ↔ q = q' := by
  constructor
  · intro h
    have hfactor : (q - q') * (M - m) = 0 := by linear_combination h
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hfactor).resolve_right (sub_pos.mpr hM).ne')
  · rintro rfl
    rfl

/-- The prescribed-mean endpoint weight is injective. -/
theorem endpointWeight_eq_endpointWeight_iff {m M μ ν : ℝ} (hM : m < M) :
    endpointWeight m M μ = endpointWeight m M ν ↔ μ = ν := by
  constructor
  · intro h
    have hmean := congrArg (fun q : ℝ => (1 - q) * m + q * M) h
    simpa only [weighted_mean_endpointWeight hM] using hmean
  · rintro rfl
    rfl

/-- Among probability weights on the two endpoints, the universal optimizer is
unique. -/
theorem weighted_log_gap_eq_optimal_iff_weight {m M q : ℝ}
    (hm : 0 < m) (hM : m < M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) =
      SharpTwoPoint.optimalLogGap m M ↔
    q = SharpTwoPoint.optimalWeight m M := by
  rw [weighted_log_gap_eq_optimal_iff hm hM hq0 hq1]
  constructor
  · intro h
    apply (weighted_mean_eq_weighted_mean_iff hM).1
    rw [h, SharpTwoPoint.weighted_mean_optimalWeight hm hM]
  · intro h
    subst q
    exact SharpTwoPoint.weighted_mean_optimalWeight hm hM

/-- For a mean in `[m,M]`, equality in the scalar universal chord bound holds
exactly at the logarithmic mean. -/
theorem log_sub_logChord_eq_optimal_iff {m M μ : ℝ}
    (hm : 0 < m) (hM : m < M) (hμlo : m ≤ μ) (hμhi : μ ≤ M) :
    Real.log μ - logChord m M μ = SharpTwoPoint.optimalLogGap m M ↔
      μ = SharpTwoPoint.logarithmicMean m M := by
  rw [log_sub_logChord_eq_weighted hM]
  have hq0 : 0 ≤ endpointWeight m M μ := endpointWeight_nonneg hM hμlo
  have hq1 : endpointWeight m M μ ≤ 1 := endpointWeight_le_one hM hμhi
  simpa only [weighted_mean_endpointWeight hM] using
    (weighted_log_gap_eq_optimal_iff (q := endpointWeight m M μ) hm hM hq0 hq1)

/-- The fixed-mean chord gap is nonnegative throughout the closed interval. -/
theorem log_sub_logChord_nonneg {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hxm : m ≤ x) (hxM : x ≤ M) :
    0 ≤ Real.log x - logChord m M x :=
  sub_nonneg.mpr (logChord_le_log hm hM hxm hxM)

/-- The fixed-mean chord gap is strictly positive at every interior point. -/
theorem log_sub_logChord_pos_of_interior {m M x : ℝ}
    (hm : 0 < m) (hM : m < M) (hx : m < x ∧ x < M) :
    0 < Real.log x - logChord m M x :=
  sub_pos.mpr (logChord_lt_log_of_interior hm hM hx)

/-- The logarithmic mean is strictly smaller than the larger endpoint. -/
theorem logarithmicMean_lt {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.logarithmicMean m M < M := by
  have hMpos : 0 < M := hm.trans hM
  have hratio : M / m ≠ 1 := ne_of_gt ((one_lt_div hm).2 hM)
  have hinvne : (M / m)⁻¹ ≠ 1 := inv_ne_one.mpr hratio
  have hlog := Real.log_lt_sub_one_of_pos
    (inv_pos.mpr (div_pos hMpos hm)) hinvne
  rw [Real.log_inv] at hlog
  have hlog' : 1 - (M / m)⁻¹ < Real.log (M / m) := by linarith
  have hmul := mul_lt_mul_of_pos_left hlog' hMpos
  have hbound : M - m < M * Real.log (M / m) := by
    calc
      M - m = M * (1 - (M / m)⁻¹) := by field_simp [hm.ne', hMpos.ne']
      _ < M * Real.log (M / m) := hmul
  exact (div_lt_iff₀ (SharpTwoPoint.log_ratio_pos hm hM)).2 hbound

/-- The canonical optimal weight is strictly positive. -/
theorem optimalWeight_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < SharpTwoPoint.optimalWeight m M :=
  div_pos (sub_pos.mpr (lt_logarithmicMean hm hM)) (sub_pos.mpr hM)

/-- The canonical optimal weight is strictly below one. -/
theorem optimalWeight_lt_one {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.optimalWeight m M < 1 := by
  dsimp [SharpTwoPoint.optimalWeight]
  apply (div_lt_one (sub_pos.mpr hM)).2
  linarith [logarithmicMean_lt hm hM]

/-- An interior prescribed mean gives a strictly positive endpoint weight. -/
theorem endpointWeight_pos {m M μ : ℝ} (hM : m < M) (hμ : m < μ) :
    0 < endpointWeight m M μ :=
  div_pos (sub_pos.mpr hμ) (sub_pos.mpr hM)

/-- A prescribed mean strictly below `M` gives endpoint weight strictly below one. -/
theorem endpointWeight_lt_one {m M μ : ℝ} (hM : m < M) (hμ : μ < M) :
    endpointWeight m M μ < 1 := by
  dsimp [endpointWeight]
  apply (div_lt_one (sub_pos.mpr hM)).2
  linarith

/-- Away from the logarithmic mean, the scalar chord gap is strictly below the
universal constant. -/
theorem log_sub_logChord_lt_optimal_of_ne {m M μ : ℝ}
    (hm : 0 < m) (hM : m < M) (hμlo : m ≤ μ) (hμhi : μ ≤ M)
    (hne : μ ≠ SharpTwoPoint.logarithmicMean m M) :
    Real.log μ - logChord m M μ < SharpTwoPoint.optimalLogGap m M := by
  apply lt_of_le_of_ne (log_sub_logChord_le_optimal hm hM hμlo hμhi)
  intro heq
  exact hne ((log_sub_logChord_eq_optimal_iff hm hM hμlo hμhi).1 heq)

/-- On `[m,M]`, the chord gap vanishes exactly at the two endpoints. -/
theorem log_sub_logChord_eq_zero_iff {m M x : ℝ}
    (hm : 0 < m) (hM : m < M) (hxm : m ≤ x) (hxM : x ≤ M) :
    Real.log x - logChord m M x = 0 ↔ x = m ∨ x = M := by
  constructor
  · intro heq
    by_cases hxm' : x = m
    · exact Or.inl hxm'
    by_cases hxM' : x = M
    · exact Or.inr hxM'
    have hxint : m < x ∧ x < M := by
      constructor
      · exact lt_of_le_of_ne hxm (Ne.symm hxm')
      · exact lt_of_le_of_ne hxM hxM'
    have hpos := log_sub_logChord_pos_of_interior hm hM hxint
    linarith
  · rintro (rfl | rfl)
    · rw [logChord_left]
      ring
    · rw [logChord_right hM]
      ring

/-- The additive-level difference is the natural-log difference scaled by
`1 / ζ / log 2`; this identity also covers Lean's degenerate value at `ζ = 0`. -/
theorem levelI_sub_levelI_eq_log_sub_log (ζ x y : ℝ) :
    levelI ζ x - levelI ζ y =
      (1 / ζ / Real.log 2) * (Real.log x - Real.log y) := by
  simp only [Meas.levelI_eq_log_mul]
  ring

end SafeAgents.SharpMeasureScalar

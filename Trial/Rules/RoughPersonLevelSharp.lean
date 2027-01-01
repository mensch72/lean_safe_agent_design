import Trial.Rules.RoughPersonLevelJensen

/-!
# The sharp Jensen gap for a two-point count law

For counts `m < M`, write `L = log (M / m)`, `x = (M - m) / L` and
`t = m / x`.  Among laws supported on `m` and `M`, the natural-log Jensen gap is
at most `t - 1 - log t`.  Equality holds for the unique mixing weight whose mean
is `x`.  The proof uses only the tangent-line inequality for `log`.
-/

namespace SafeAgents.SharpTwoPoint

open SafeAgents

/-- A law putting weight `1 - q` on `false` and weight `q` on `true`. -/
noncomputable def law (q : ℝ) : Meas ℝ Bool :=
  (1 - q) • Meas.pure false + q • Meas.pure true

/-- The two endpoint counts. -/
def count (m M : ℝ) : Bool → ℝ
  | false => m
  | true => M

/-- The two-point law is a probability law when its weights are nonnegative. -/
theorem law_isProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Meas.IsProb (law q) := by
  constructor
  · intro b
    cases b <;>
      simp [law, Meas.pure, sub_nonneg.mpr hq1, hq0]
  · rw [Meas.mass_eq_expect]
    simp [law, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- Expectation under the two-point law is the weighted two-term average. -/
theorem expect_law (q : ℝ) (f : Bool → ℝ) :
    Meas.expect (law q) f = (1 - q) * f false + q * f true := by
  simp only [law, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- The exact natural-log Jensen gap of a two-point law. -/
theorem expect_log_gap (m M q : ℝ) :
    Real.log (Meas.expect (law q) (count m M)) -
        Meas.expect (law q) (fun b => Real.log (count m M b)) =
      Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) := by
  rw [expect_law, expect_law]
  rfl

/-- The exact additive-level Jensen gap of a two-point law. -/
theorem expect_levelI_gap (ζ m M q : ℝ) :
    levelI ζ (Meas.expect (law q) (count m M)) -
        Meas.expect (law q) (fun b => levelI ζ (count m M b)) =
      (1 / ζ) * (Real.logb 2 ((1 - q) * m + q * M) -
        ((1 - q) * Real.logb 2 m + q * Real.logb 2 M)) := by
  rw [expect_law, expect_law]
  simp only [count, levelI]
  ring

/-- The logarithmic mean of two distinct positive counts. -/
noncomputable def logarithmicMean (m M : ℝ) : ℝ :=
  (M - m) / Real.log (M / m)

/-- The ratio `m / logarithmicMean m M` parameterizing the optimal gap. -/
noncomputable def gapParameter (m M : ℝ) : ℝ :=
  m / logarithmicMean m M

/-- The sharp natural-log Jensen gap over all two-point laws on `m` and `M`. -/
noncomputable def optimalLogGap (m M : ℝ) : ℝ :=
  gapParameter m M - 1 - Real.log (gapParameter m M)

/-- The mixing weight on `M` whose two-point mean is the logarithmic mean. -/
noncomputable def optimalWeight (m M : ℝ) : ℝ :=
  (logarithmicMean m M - m) / (M - m)

theorem log_ratio_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < Real.log (M / m) := by
  exact Real.log_pos ((one_lt_div hm).2 hM)

theorem log_ratio_eq {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (M / m) = Real.log M - Real.log m := by
  exact Real.log_div (hm.trans hM).ne' hm.ne'

theorem logarithmicMean_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < logarithmicMean m M := by
  exact div_pos (sub_pos.mpr hM) (log_ratio_pos hm hM)

theorem gapParameter_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < gapParameter m M := by
  exact div_pos hm (logarithmicMean_pos hm hM)

theorem sub_eq_logarithmicMean_mul_log_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    M - m = logarithmicMean m M * Real.log (M / m) := by
  dsimp [logarithmicMean]
  field_simp [(log_ratio_pos hm hM).ne']

theorem gapParameter_mul_logarithmicMean {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    gapParameter m M * logarithmicMean m M = m := by
  dsimp [gapParameter]
  field_simp [(logarithmicMean_pos hm hM).ne']

theorem log_gapParameter {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (gapParameter m M) =
      Real.log m - Real.log (logarithmicMean m M) := by
  exact Real.log_div hm.ne' (logarithmicMean_pos hm hM).ne'

theorem weighted_mean_eq_factor {m M : ℝ} (hm : 0 < m) (hM : m < M) (q : ℝ) :
    (1 - q) * m + q * M = logarithmicMean m M *
      (gapParameter m M + q * Real.log (M / m)) := by
  have h₁ := sub_eq_logarithmicMean_mul_log_ratio hm hM
  have h₂ := gapParameter_mul_logarithmicMean hm hM
  calc
    (1 - q) * m + q * M = m + q * (M - m) := by ring
    _ = gapParameter m M * logarithmicMean m M +
        q * (logarithmicMean m M * Real.log (M / m)) := by rw [h₁, h₂]
    _ = logarithmicMean m M *
        (gapParameter m M + q * Real.log (M / m)) := by ring

/-- The sharp upper bound for the natural-log gap of any two-point law. -/
theorem weighted_log_gap_le_optimal {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) ≤ optimalLogGap m M := by
  have hx := logarithmicMean_pos hm hM
  have hqM : 0 ≤ q * (M - m) := mul_nonneg hq0 (sub_pos.mpr hM).le
  have hmean : m ≤ (1 - q) * m + q * M := by
    rw [show (1 - q) * m + q * M = m + q * (M - m) by ring]
    linarith
  have hmeanpos : 0 < (1 - q) * m + q * M := hm.trans_le hmean
  have htangent := Real.log_le_sub_one_of_pos (div_pos hmeanpos hx)
  rw [Real.log_div hmeanpos.ne' hx.ne'] at htangent
  have hdiv : ((1 - q) * m + q * M) / logarithmicMean m M =
      gapParameter m M + q * Real.log (M / m) := by
    rw [weighted_mean_eq_factor hm hM q]
    field_simp [hx.ne']
  have hchord : (1 - q) * Real.log m + q * Real.log M =
      Real.log m + q * Real.log (M / m) := by
    rw [log_ratio_eq hm hM]
    ring
  rw [hchord]
  dsimp only [optimalLogGap]
  have hlogt := log_gapParameter hm hM
  linarith

/-- Equality holds precisely when the weighted mean is the logarithmic mean. -/
theorem weighted_log_gap_eq_optimal_of_mean {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hmean : (1 - q) * m + q * M = logarithmicMean m M) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) = optimalLogGap m M := by
  have hx := logarithmicMean_pos hm hM
  have hfactor := weighted_mean_eq_factor hm hM q
  have hsum : gapParameter m M + q * Real.log (M / m) = 1 := by
    apply mul_left_cancel₀ hx.ne'
    calc
      logarithmicMean m M * (gapParameter m M + q * Real.log (M / m)) =
          (1 - q) * m + q * M := hfactor.symm
      _ = logarithmicMean m M := hmean
      _ = logarithmicMean m M * 1 := (mul_one _).symm
  have hchord : (1 - q) * Real.log m + q * Real.log M =
      Real.log m + q * Real.log (M / m) := by
    rw [log_ratio_eq hm hM]
    ring
  rw [hmean, hchord]
  dsimp only [optimalLogGap]
  have hlogt := log_gapParameter hm hM
  linarith

/-- The canonical optimal weight gives the logarithmic mean. -/
theorem weighted_mean_optimalWeight {m M : ℝ} (_hm : 0 < m) (hM : m < M) :
    (1 - optimalWeight m M) * m + optimalWeight m M * M =
      logarithmicMean m M := by
  dsimp [optimalWeight]
  field_simp [(sub_pos.mpr hM).ne'] ; ring

/-- The canonical optimal weight attains the sharp gap bound. -/
theorem weighted_log_gap_optimalWeight {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log ((1 - optimalWeight m M) * m + optimalWeight m M * M) -
        ((1 - optimalWeight m M) * Real.log m +
          optimalWeight m M * Real.log M) = optimalLogGap m M := by
  exact weighted_log_gap_eq_optimal_of_mean hm hM (weighted_mean_optimalWeight hm hM)

/-- The logarithmic mean is at least the smaller endpoint. -/
theorem le_logarithmicMean {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    m ≤ logarithmicMean m M := by
  have hMpos : 0 < M := hm.trans hM
  have hlog := Real.log_le_sub_one_of_pos (div_pos hMpos hm)
  have hmul := mul_le_mul_of_nonneg_left hlog hm.le
  have hbound : m * Real.log (M / m) ≤ M - m := by
    calc
      m * Real.log (M / m) ≤ m * (M / m - 1) := hmul
      _ = M - m := by field_simp [hm.ne']
  exact (le_div_iff₀ (log_ratio_pos hm hM)).2 hbound

/-- The logarithmic mean is at most the larger endpoint. -/
theorem logarithmicMean_le {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    logarithmicMean m M ≤ M := by
  have hMpos : 0 < M := hm.trans hM
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hMpos hm)
  have hmul := mul_le_mul_of_nonneg_left hlog hMpos.le
  have hbound : M - m ≤ M * Real.log (M / m) := by
    calc
      M - m = M * (1 - (M / m)⁻¹) := by field_simp [hm.ne', hMpos.ne']
      _ ≤ M * Real.log (M / m) := hmul
  exact (div_le_iff₀ (log_ratio_pos hm hM)).2 hbound

/-- The canonical optimal weight is nonnegative. -/
theorem optimalWeight_nonneg {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 ≤ optimalWeight m M := by
  exact div_nonneg (sub_nonneg.mpr (le_logarithmicMean hm hM)) (sub_pos.mpr hM).le

/-- The canonical optimal weight is at most one. -/
theorem optimalWeight_le_one {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalWeight m M ≤ 1 := by
  apply (div_le_one (sub_pos.mpr hM)).2
  have h₁ := le_logarithmicMean hm hM
  have h₂ := logarithmicMean_le hm hM
  linarith

end SafeAgents.SharpTwoPoint

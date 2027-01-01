import Trial.Rules.RoughSharpJensenLevelITransfer
import Trial.Rules.RoughSharpJensenMeasureEquality
import Trial.Rules.RoughSharpJensenTwoPointStability

namespace SafeAgents.SharpVariance

open MeasureTheory Set Function
open SafeAgents

/-- The upper Padé estimate for the logarithm on `[1, ∞)`. -/
theorem log_le_pade_upper {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (r - 1 / r) / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hinv : 1 / r ≤ 1 := by
    rw [div_le_one hr0]
    exact hr
  have hY : 0 ≤ (r - 1 / r) / 2 := by linarith
  have hpoly : r ≤ 1 + (r - 1 / r) / 2 + ((r - 1 / r) / 2) ^ 2 / 2 := by
    have hid : 1 + (r - 1 / r) / 2 + ((r - 1 / r) / 2) ^ 2 / 2 - r =
        (r - 1) ^ 4 / (8 * r ^ 2) := by
      field_simp [hr0.ne']
      ring
    have hn : 0 ≤ (r - 1) ^ 4 / (8 * r ^ 2) := by positivity
    linarith
  have hexp : 1 + (r - 1 / r) / 2 + ((r - 1 / r) / 2) ^ 2 / 2 ≤
      Real.exp ((r - 1 / r) / 2) :=
    Real.quadratic_le_exp_of_nonneg hY
  exact (Real.log_le_iff_le_exp hr0).2 (hpoly.trans hexp)

/-- The lower Padé estimate for the logarithm on `[1, ∞)`. -/
theorem pade_lower_le_log {r : ℝ} (hr : 1 ≤ r) :
    2 * (r - 1) / (r + 1) ≤ Real.log r := by
  have h := Real.le_log_one_add_of_nonneg (x := r - 1) (sub_nonneg.mpr hr)
  convert h using 1 <;> ring

/-- Quadratic bounds for the tangent remainder when `1 ≤ r`. -/
theorem remainder_bounds_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    (r - 1) ^ 2 / (2 * r ^ 2) ≤ r - 1 - Real.log r ∧
      r - 1 - Real.log r ≤ (r - 1) ^ 2 / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hupperlog := log_le_pade_upper hr
  have hlowerlog := pade_lower_le_log hr
  constructor
  · have hid : r - 1 - (r - 1 / r) / 2 - (r - 1) ^ 2 / (2 * r ^ 2) =
        (r - 1) ^ 3 / (2 * r ^ 2) := by
      field_simp [hr0.ne']
      ring
    have hn : 0 ≤ (r - 1) ^ 3 / (2 * r ^ 2) :=
      div_nonneg (pow_nonneg hr1 3) (by positivity)
    linarith
  · have hid : 2 * (r - 1) / (r + 1) - (r - 1 - (r - 1) ^ 2 / 2) =
        (r - 1) ^ 3 / (2 * (r + 1)) := by
      field_simp [show r + 1 ≠ 0 by linarith]
      ring
    have hn : 0 ≤ (r - 1) ^ 3 / (2 * (r + 1)) :=
      div_nonneg (pow_nonneg hr1 3) (by positivity)
    linarith

/-- Quadratic bounds for the tangent remainder when `0 < r ≤ 1`. -/
theorem remainder_bounds_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r - 1) ^ 2 / 2 ≤ r - 1 - Real.log r ∧
      r - 1 - Real.log r ≤ (r - 1) ^ 2 / (2 * r ^ 2) := by
  have hs : 1 ≤ 1 / r := by
    rw [le_div_iff₀ hr0]
    simpa using hr1
  have hs0 : 0 < 1 / r := by positivity
  have hlog : Real.log (1 / r) = -Real.log r := by
    rw [Real.log_div one_ne_zero hr0.ne', Real.log_one]
    ring
  have hlowerlog := pade_lower_le_log hs
  have hupperlog := log_le_pade_upper hs
  rw [hlog] at hlowerlog hupperlog
  have hr1' : r - 1 ≤ 0 := sub_nonpos.mpr hr1
  constructor
  · have hid : r - 1 + 2 * (1 / r - 1) / (1 / r + 1) - (r - 1) ^ 2 / 2 =
        -(r - 1) ^ 3 / (2 * (r + 1)) := by
      field_simp [hr0.ne', show r + 1 ≠ 0 by linarith]
      ring
    have hn : 0 ≤ -(r - 1) ^ 3 / (2 * (r + 1)) := by
      have hc : 0 ≤ -(r - 1) ^ 3 := by
        have hcube : (r - 1) ^ 3 ≤ 0 := by
          calc
            (r - 1) ^ 3 = (r - 1) * (r - 1) ^ 2 := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr1' (sq_nonneg _)
        exact neg_nonneg.mpr hcube
      exact div_nonneg hc (by positivity)
    linarith
  · have hid : (r - 1) ^ 2 / (2 * r ^ 2) -
        (r - 1 + (1 / r - 1 / (1 / r)) / 2) =
        -(r - 1) ^ 3 / (2 * r ^ 2) := by
      field_simp [hr0.ne']
      ring
    have hn : 0 ≤ -(r - 1) ^ 3 / (2 * r ^ 2) := by
      have hc : 0 ≤ -(r - 1) ^ 3 := by
        have hcube : (r - 1) ^ 3 ≤ 0 := by
          calc
            (r - 1) ^ 3 = (r - 1) * (r - 1) ^ 2 := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr1' (sq_nonneg _)
        exact neg_nonneg.mpr hcube
      exact div_nonneg hc (by positivity)
    linarith

/-- The tangent remainder written as a ratio remainder. -/
theorem tangentGap_eq_ratio_remainder {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Real.log μ + (x - μ) / μ - Real.log x =
      (x / μ - 1) - Real.log (x / μ) := by
  rw [Real.log_div hx.ne' hμ.ne']
  field_simp [hμ.ne']
  ring

/-- The two pointwise quadratic supports on a positive interval. -/
theorem pointwise_quadratic_bounds {m M μ x : ℝ} (hm : 0 < m) (hM : m < M)
    (hμ : m ≤ μ ∧ μ ≤ M) (hx : m ≤ x ∧ x ≤ M) :
    Real.log x ≤ Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * M ^ 2) ∧
      Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * m ^ 2) ≤ Real.log x := by
  have hμ0 : 0 < μ := hm.trans_le hμ.1
  have hx0 : 0 < x := hm.trans_le hx.1
  have hM0 : 0 < M := hm.trans hM
  have hratio : 0 < x / μ := div_pos hx0 hμ0
  have hrem : Real.log μ + (x - μ) / μ - Real.log x =
      (x / μ - 1) - Real.log (x / μ) := tangentGap_eq_ratio_remainder hμ0 hx0
  rcases le_total μ x with hμx | hxμ
  · have hr : 1 ≤ x / μ := by
      rw [le_div_iff₀ hμ0]
      simpa using hμx
    have h := remainder_bounds_of_one_le hr
    have hlow : (x - μ) ^ 2 / (2 * x ^ 2) ≤
        Real.log μ + (x - μ) / μ - Real.log x := by
      rw [hrem]
      convert h.1 using 1 <;> field_simp [hμ0.ne', hx0.ne'] <;> ring
    have hhigh : Real.log μ + (x - μ) / μ - Real.log x ≤
        (x - μ) ^ 2 / (2 * μ ^ 2) := by
      rw [hrem]
      convert h.2 using 1 <;> field_simp [hμ0.ne', hx0.ne'] <;> ring
    constructor
    · have hden : (x - μ) ^ 2 / (2 * M ^ 2) ≤ (x - μ) ^ 2 / (2 * x ^ 2) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by have h := pow_le_pow_left₀ hx0.le hx.2 2; linarith)
      linarith
    · have hden : (x - μ) ^ 2 / (2 * μ ^ 2) ≤ (x - μ) ^ 2 / (2 * m ^ 2) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by have h := pow_le_pow_left₀ hm.le hμ.1 2; linarith)
      linarith
  · have hr : x / μ ≤ 1 := by
      rw [div_le_one hμ0]
      exact hxμ
    have h := remainder_bounds_of_le_one hratio hr
    have hlow : (x - μ) ^ 2 / (2 * μ ^ 2) ≤
        Real.log μ + (x - μ) / μ - Real.log x := by
      rw [hrem]
      convert h.1 using 1 <;> field_simp [hμ0.ne', hx0.ne'] <;> ring
    have hhigh : Real.log μ + (x - μ) / μ - Real.log x ≤
        (x - μ) ^ 2 / (2 * x ^ 2) := by
      rw [hrem]
      convert h.2 using 1 <;> field_simp [hμ0.ne', hx0.ne'] <;> ring
    constructor
    · have hden : (x - μ) ^ 2 / (2 * M ^ 2) ≤ (x - μ) ^ 2 / (2 * μ ^ 2) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by have h := pow_le_pow_left₀ hμ0.le hμ.2 2; linarith)
      linarith
    · have hden : (x - μ) ^ 2 / (2 * x ^ 2) ≤ (x - μ) ^ 2 / (2 * m ^ 2) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by have h := pow_le_pow_left₀ hm.le hx.1 2; linarith)
      linarith

end SafeAgents.SharpVariance

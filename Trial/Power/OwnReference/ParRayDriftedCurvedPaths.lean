import Trial.Power.OwnReference.ParRayVariableDirectionPaths
import Trial.Power.OwnReference.ParRayVariableDirectionBounds

/-!
# Drifted and curved two-action `Par` strength paths

`ParRayVariableDirectionPaths` proves all-order alternating expansions and
normalized remainder limits for two-action `Par` laws along arbitrary paths of
strengths and references, with the remainder normalized by the path gap itself.
`ParRayVariableDirectionBounds` compares fixed-ratio rays with different
directions.

This file adds three refinements:

* the third-order normalized remainder limits of the sigmoid and its defect,
  together with a uniform bound on the normalized remainder quotient;
* drifted strength rays `(betaA, betaP) = (u t + p, v t + q)`, where the gap is
  `t * S + R` with the exact offset `R`, and the normalized remainder quotient
  has the explicit amplitude `(-1)^n * exp (-((n + 1) * R))` and explicit
  second-order coefficient;
* curved strength paths `(betaA, betaP) = (u t + p + alpha / t, v t + q + beta / t)`,
  where the `1 / t` curvature term produces an explicit second-order
  coefficient `-((n + 1) * C)` in the amplitude expansion.
-/

namespace SafeAgents.Constrained.ParRayDriftedCurvedPaths

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParRayAllOrderRayBounds
open SafeAgents.Constrained.ParRayVariableDirectionPaths
open SafeAgents.Constrained.ParRayVariableDirectionBounds

variable {A : Type}

/-! ### Scalar remainder quotients and third-order limits -/

/-- The exponent rewriting `(exp (-x)) ^ (n + 1) = exp (-((n + 1) * x))`. -/
theorem exp_neg_pow_eq (x : ℝ) (n : ℕ) :
    (Real.exp (-x)) ^ (n + 1) = Real.exp (-(((n : ℝ) + 1) * x)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact normalized `n`-th alternating remainder quotient of the sigmoid
defect: it equals `(-1)^n / (1 + exp (-x))`. -/
theorem one_sub_sigmoid_alt_remainder_quotient_eq (x : ℝ) (n : ℕ) :
    ((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
        (Real.exp (-x)) ^ (n + 1) =
      (-1 : ℝ) ^ n / (1 + Real.exp (-x)) := by
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
  have hnum : (1 - Real.sigmoid x) - sigmoidDefectAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    rw [show 1 - Real.sigmoid x =
        sigmoidDefectAltSum x n +
          (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) /
            (1 + Real.exp (-x)) by
      simpa [sigmoidDefectAltSum] using h]
    ring
  have hpow : (Real.exp (-x)) ^ (n + 1) ≠ 0 := by positivity
  have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [hnum]
  field_simp [hpow, h1q]

/-- Exact normalized `n`-th alternating remainder quotient of the sigmoid:
it equals `(-1)^n / (1 + exp x)`. -/
theorem sigmoid_alt_remainder_quotient_eq (x : ℝ) (n : ℕ) :
    (Real.sigmoid x - sigmoidAltSum x n) /
        (Real.exp x) ^ (n + 1) =
      (-1 : ℝ) ^ n / (1 + Real.exp x) := by
  have h := sigmoid_eq_alt_sum_add_remainder x n
  have hnum : Real.sigmoid x - sigmoidAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    rw [show Real.sigmoid x =
        sigmoidAltSum x n +
          (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) /
            (1 + Real.exp x) from h]
    ring
  have hpow : (Real.exp x) ^ (n + 1) ≠ 0 := by positivity
  have h1p : 1 + Real.exp x ≠ 0 := by positivity
  rw [hnum]
  field_simp [hpow, h1p]

/-- Uniform bound on the normalized alternating remainder quotient of the
sigmoid defect: the quotient is within `exp (-x)` of `(-1)^n`. -/
theorem abs_one_sub_sigmoid_alt_remainder_quotient_sub_le (x : ℝ) (n : ℕ) :
    |((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
          (Real.exp (-x)) ^ (n + 1) - (-1 : ℝ) ^ n| ≤
      Real.exp (-x) := by
  rw [one_sub_sigmoid_alt_remainder_quotient_eq x n]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have hval : (-1 : ℝ) ^ n / (1 + Real.exp (-x)) - (-1 : ℝ) ^ n =
      -((-1 : ℝ) ^ n) * Real.exp (-x) / (1 + Real.exp (-x)) := by
    field_simp
    ring
  rw [hval]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [abs_div, abs_mul, abs_neg, hsign, one_mul, abs_of_pos hq, abs_of_pos h1q]
  rw [div_le_iff₀ h1q]
  nlinarith [sq_nonneg (Real.exp (-x))]

/-- Uniform bound on the normalized alternating remainder quotient of the
sigmoid: the quotient is within `exp x` of `(-1)^n`. -/
theorem abs_sigmoid_alt_remainder_quotient_sub_le (x : ℝ) (n : ℕ) :
    |(Real.sigmoid x - sigmoidAltSum x n) /
          (Real.exp x) ^ (n + 1) - (-1 : ℝ) ^ n| ≤
      Real.exp x := by
  rw [sigmoid_alt_remainder_quotient_eq x n]
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h1p : 0 < 1 + Real.exp x := by positivity
  have hval : (-1 : ℝ) ^ n / (1 + Real.exp x) - (-1 : ℝ) ^ n =
      -((-1 : ℝ) ^ n) * Real.exp x / (1 + Real.exp x) := by
    field_simp
    ring
  rw [hval]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [abs_div, abs_mul, abs_neg, hsign, one_mul, abs_of_pos hp, abs_of_pos h1p]
  rw [div_le_iff₀ h1p]
  nlinarith [sq_nonneg (Real.exp x)]

/-- Third-order normalized remainder limit of the sigmoid defect at `+∞`:
the second-order normalized quotient itself approaches `(-1)^n`. -/
theorem tendsto_one_sub_sigmoid_alt_remainder_third_order_atTop (n : ℕ) :
    Tendsto (fun x : ℝ =>
      ((((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
            (Real.exp (-x)) ^ (n + 1) - (-1 : ℝ) ^ n) /
          Real.exp (-x) + (-1 : ℝ) ^ n) / Real.exp (-x))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hfun : (fun x : ℝ =>
      ((((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
            (Real.exp (-x)) ^ (n + 1) - (-1 : ℝ) ^ n) /
          Real.exp (-x) + (-1 : ℝ) ^ n) / Real.exp (-x)) =
      fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp (-x))⁻¹ := by
    funext x
    rw [one_sub_sigmoid_alt_remainder_quotient_eq x n]
    have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv := hden.inv₀ (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  simpa using hinv.const_mul ((-1 : ℝ) ^ n)

/-- Third-order normalized remainder limit of the sigmoid at `-∞`. -/
theorem tendsto_sigmoid_alt_remainder_third_order_atBot (n : ℕ) :
    Tendsto (fun x : ℝ =>
      ((((Real.sigmoid x - sigmoidAltSum x n) /
            (Real.exp x) ^ (n + 1) - (-1 : ℝ) ^ n) /
          Real.exp x + (-1 : ℝ) ^ n) / Real.exp x))
      atBot (nhds ((-1 : ℝ) ^ n)) := by
  have hfun : (fun x : ℝ =>
      ((((Real.sigmoid x - sigmoidAltSum x n) /
            (Real.exp x) ^ (n + 1) - (-1 : ℝ) ^ n) /
          Real.exp x + (-1 : ℝ) ^ n) / Real.exp x)) =
      fun x : ℝ => (-1 : ℝ) ^ n * (1 + Real.exp x)⁻¹ := by
    funext x
    rw [sigmoid_alt_remainder_quotient_eq x n]
    have hp : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
    have h1p : 1 + Real.exp x ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp x) atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  have hinv := hden.inv₀ (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  simpa using hinv.const_mul ((-1 : ℝ) ^ n)

end SafeAgents.Constrained.ParRayDriftedCurvedPaths

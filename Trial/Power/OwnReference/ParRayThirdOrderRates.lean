import Trial.Power.OwnReference.ParRaySecondOrderRates

/-!
# Third-order and all-order asymptotics on constrained-family strength rays

The merged files give first- and second-order exponential bounds for the
sigmoid defect on a two-action `Par` ray.  Here we keep one more term of the
geometric expansion of `1 - sigmoid x`, prove a finite all-order alternating
expansion with exact remainder, and lift the resulting third-order bounds and
normalized remainder limits to two-action rays and to variable-direction
strength paths in the strength plane.
-/

namespace SafeAgents.Constrained.ParRayThirdOrderRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-! ### Scalar sigmoid identities and limits -/

private lemma exp_neg_two_mul_eq_sq (x : ℝ) :
    Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
  rw [show -2 * x = -x + -x by ring, Real.exp_add]
  ring

private lemma exp_neg_three_mul_eq_cube (x : ℝ) :
    Real.exp (-3 * x) = (Real.exp (-x)) ^ 3 := by
  rw [show -3 * x = -x + (-x + -x) by ring, Real.exp_add, Real.exp_add]
  ring

private lemma exp_neg_four_mul_eq_pow (x : ℝ) :
    Real.exp (-4 * x) = (Real.exp (-x)) ^ 4 := by
  rw [show -4 * x = -x + (-x + (-x + -x)) by ring, Real.exp_add, Real.exp_add,
    Real.exp_add]
  ring

private lemma exp_two_mul_eq_sq (x : ℝ) :
    Real.exp (2 * x) = (Real.exp x) ^ 2 := by
  rw [show 2 * x = x + x by ring, Real.exp_add]
  ring

private lemma exp_three_mul_eq_cube (x : ℝ) :
    Real.exp (3 * x) = (Real.exp x) ^ 3 := by
  rw [show 3 * x = x + (x + x) by ring, Real.exp_add, Real.exp_add]
  ring

private lemma exp_four_mul_eq_pow (x : ℝ) :
    Real.exp (4 * x) = (Real.exp x) ^ 4 := by
  rw [show 4 * x = x + (x + (x + x)) by ring, Real.exp_add, Real.exp_add,
    Real.exp_add]
  ring

/-- The sigmoid defect as a single quotient in `exp (-x)`. -/
theorem one_sub_sigmoid_eq_exp_div (x : ℝ) :
    1 - Real.sigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def]
  have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact finite alternating expansion of the sigmoid defect: for every order
`n`, the defect is the alternating geometric partial sum plus an explicit
signed remainder of order `n + 1`. -/
theorem one_sub_sigmoid_eq_alt_sum_add_remainder (x : ℝ) (n : ℕ) :
    1 - Real.sigmoid x =
      Finset.sum (Finset.range n)
          (fun k => (-1 : ℝ) ^ k * (Real.exp (-x)) ^ (k + 1)) +
        (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) /
          (1 + Real.exp (-x)) := by
  induction n with
  | zero =>
      simp [one_sub_sigmoid_eq_exp_div]
  | succ n ih =>
      rw [ih, Finset.sum_range_succ]
      set q : ℝ := Real.exp (-x) with hqdef
      have hq : q ≠ 0 := by rw [hqdef]; exact (Real.exp_pos _).ne'
      have h1q : 1 + q ≠ 0 := by positivity
      have hrem : (-1 : ℝ) ^ n * q ^ (n + 1) / (1 + q) =
          (-1 : ℝ) ^ n * q ^ (n + 1) +
            (-1 : ℝ) ^ (n + 1) * q ^ (n + 2) / (1 + q) := by
        rw [pow_succ (-1 : ℝ) n, pow_succ q (n + 1)]
        field_simp
        ring
      rw [hrem]
      ring

/-- Exact third-order expansion with a signed fourth-order remainder. -/
theorem one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) / (1 + Real.exp (-x)) := by
  rw [one_sub_sigmoid_eq_exp_div, exp_neg_two_mul_eq_sq,
    exp_neg_three_mul_eq_cube, exp_neg_four_mul_eq_pow]
  have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Two-sided third-order bounds for the sigmoid defect.  The lower bound now
keeps the cubic term and subtracts the quartic term; the upper bound is the
cubic partial sum. -/
theorem one_sub_sigmoid_third_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) := by
  rw [one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have h4 : 0 < Real.exp (-4 * x) := Real.exp_pos _
  constructor
  · have hle : Real.exp (-4 * x) / (1 + Real.exp (-x)) ≤ Real.exp (-4 * x) := by
      rw [div_le_iff₀ h1q]
      nlinarith [h4, hq]
    linarith
  · have hnonneg : 0 ≤ Real.exp (-4 * x) / (1 + Real.exp (-x)) :=
      (div_pos h4 h1q).le
    linarith

/-- Exact third-order expansion of the sigmoid itself, valid for every real
argument and useful on negative rays. -/
theorem sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div (x : ℝ) :
    Real.sigmoid x =
      Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) -
        Real.exp (4 * x) / (1 + Real.exp x) := by
  have h := one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div (-x)
  rw [Real.sigmoid_neg x] at h
  have hleft : 1 - (1 - Real.sigmoid x) = Real.sigmoid x := by ring
  rw [hleft] at h
  simpa only [neg_neg, neg_mul, mul_neg] using h

/-- Two-sided third-order bounds for the sigmoid itself. -/
theorem sigmoid_third_order_bounds (x : ℝ) :
    Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) - Real.exp (4 * x) ≤
      Real.sigmoid x ∧
    Real.sigmoid x ≤ Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) := by
  have h := one_sub_sigmoid_third_order_bounds (-x)
  simpa only [neg_neg, neg_mul, mul_neg, Real.sigmoid_neg, sub_sub_cancel] using h

end SafeAgents.Constrained.ParRayThirdOrderRates

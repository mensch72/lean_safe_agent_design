import Trial.Power.OwnReference.ParRayThirdOrderRates

/-!
# Fourth-order defect asymptotics on constrained-family strength rays

The merged third-order file gives scalar expansions through the cubic term.
Here we retain the quartic term and an exact quintic remainder, prove the
corresponding two-sided bounds, and identify the normalized fourth-order
coefficient and remainder.  The normalized coefficient limit is then lifted
to two-action `Par` rays and to the explicit high-point diagonal.
-/

namespace SafeAgents.Constrained.ParRayFourthOrderRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

private lemma fourth_exp_neg_two_mul_eq_sq (x : ℝ) :
    Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
  rw [show -2 * x = -x + -x by ring, Real.exp_add]
  ring

private lemma fourth_exp_neg_three_mul_eq_cube (x : ℝ) :
    Real.exp (-3 * x) = (Real.exp (-x)) ^ 3 := by
  rw [show -3 * x = -x + (-x + -x) by ring, Real.exp_add, Real.exp_add]
  ring

private lemma fourth_exp_neg_four_mul_eq_pow (x : ℝ) :
    Real.exp (-4 * x) = (Real.exp (-x)) ^ 4 := by
  rw [show -4 * x = -x + (-x + (-x + -x)) by ring, Real.exp_add, Real.exp_add,
    Real.exp_add]
  ring

private lemma fourth_exp_neg_five_mul_eq_pow (x : ℝ) :
    Real.exp (-5 * x) = (Real.exp (-x)) ^ 5 := by
  rw [show -5 * x = -x + (-x + (-x + (-x + -x))) by ring, Real.exp_add,
    Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- The exact fourth-order expansion of the sigmoid defect, with a positive
quintic remainder divided by `1 + exp (-x)`. -/
theorem one_sub_sigmoid_fourth_order_expansion (x : ℝ) :
    1 - Real.sigmoid x =
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) / (1 + Real.exp (-x)) := by
  rw [one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div]
  rw [fourth_exp_neg_four_mul_eq_pow, fourth_exp_neg_five_mul_eq_pow]
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Two-sided fourth-order bounds for the sigmoid defect.  The exact remainder
is nonnegative and at most the quintic exponential. -/
theorem one_sub_sigmoid_fourth_order_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) - Real.exp (-4 * x) ≤
      1 - Real.sigmoid x ∧
    1 - Real.sigmoid x ≤
      Real.exp (-x) - Real.exp (-2 * x) + Real.exp (-3 * x) -
        Real.exp (-4 * x) + Real.exp (-5 * x) := by
  rw [one_sub_sigmoid_fourth_order_expansion]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-x) := by positivity
  have h5 : 0 < Real.exp (-5 * x) := Real.exp_pos _
  constructor
  · have hnonneg : 0 ≤ Real.exp (-5 * x) / (1 + Real.exp (-x)) :=
      (div_pos h5 hden).le
    linarith
  · have hdiv : Real.exp (-5 * x) / (1 + Real.exp (-x)) ≤ Real.exp (-5 * x) := by
      rw [div_le_iff₀ hden]
      nlinarith [h5, hq]
    linarith

/-- The mirror fourth-order expansion of the sigmoid itself, useful on
negative strength rays. -/
theorem sigmoid_fourth_order_expansion (x : ℝ) :
    Real.sigmoid x =
      Real.exp x - Real.exp (2 * x) + Real.exp (3 * x) - Real.exp (4 * x) +
        Real.exp (5 * x) / (1 + Real.exp x) := by
  have h := one_sub_sigmoid_fourth_order_expansion (-x)
  rw [Real.sigmoid_neg x] at h
  have hleft : 1 - (1 - Real.sigmoid x) = Real.sigmoid x := by ring
  rw [hleft] at h
  simpa only [neg_neg, neg_mul, mul_neg] using h

/-- The normalized fourth-order coefficient of the sigmoid defect converges
to `-1`.  In fact, the normalized quotient is exactly `-(1 + exp (-x))⁻¹`. -/
theorem tendsto_one_sub_sigmoid_fourth_order_coefficient :
    Tendsto (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x) + Real.exp (-2 * x) -
        Real.exp (-3 * x)) / (Real.exp (-x)) ^ 4)
      atTop (nhds (-1)) := by
  have hfun : (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x) + Real.exp (-2 * x) -
        Real.exp (-3 * x)) / (Real.exp (-x)) ^ 4) =
      (fun x : ℝ => -((1 + Real.exp (-x))⁻¹)) := by
    funext x
    rw [one_sub_sigmoid_eq_exp_sub_sq_add_cube_sub_fourth_div]
    rw [fourth_exp_neg_two_mul_eq_sq, fourth_exp_neg_three_mul_eq_cube,
      fourth_exp_neg_four_mul_eq_pow]
    have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv := hden.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simpa using hinv.neg

/-- After all four exponential terms are subtracted, the normalized quintic
remainder converges to `1`; its quotient is exactly `(1 + exp (-x))⁻¹`. -/
theorem tendsto_one_sub_sigmoid_fourth_order_remainder :
    Tendsto (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x) + Real.exp (-2 * x) -
        Real.exp (-3 * x) + Real.exp (-4 * x)) / (Real.exp (-x)) ^ 5)
      atTop (nhds 1) := by
  have hfun : (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x) + Real.exp (-2 * x) -
        Real.exp (-3 * x) + Real.exp (-4 * x)) / (Real.exp (-x)) ^ 5) =
      (fun x : ℝ => (1 + Real.exp (-x))⁻¹) := by
    funext x
    rw [one_sub_sigmoid_fourth_order_expansion]
    rw [fourth_exp_neg_two_mul_eq_sq, fourth_exp_neg_three_mul_eq_cube,
      fourth_exp_neg_four_mul_eq_pow, fourth_exp_neg_five_mul_eq_pow]
    have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv := hden.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simpa using hinv

/-- Fourth-order exponential bounds on any two-action `Par` strength ray. -/
theorem one_sub_law_withStrengths_ray_two_fourth_order_exp_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) :
    Real.exp (-parRayAffineGap P c r u v a b t) -
        Real.exp (-2 * parRayAffineGap P c r u v a b t) +
        Real.exp (-3 * parRayAffineGap P c r u v a b t) -
        Real.exp (-4 * parRayAffineGap P c r u v a b t) ≤
      1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      Real.exp (-parRayAffineGap P c r u v a b t) -
        Real.exp (-2 * parRayAffineGap P c r u v a b t) +
        Real.exp (-3 * parRayAffineGap P c r u v a b t) -
        Real.exp (-4 * parRayAffineGap P c r u v a b t) +
        Real.exp (-5 * parRayAffineGap P c r u v a b t) := by
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact one_sub_sigmoid_fourth_order_bounds _

/-- On a ray with strictly positive slope gap, the normalized fourth-order
defect coefficient converges to `-1`.  The fixed residual score only shifts
the affine gap and therefore does not affect the limit. -/
theorem tendsto_one_sub_law_withStrengths_ray_two_fourth_order_coefficient
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : 0 < parRaySlope P c r u v a - parRaySlope P c r u v b) :
    Tendsto (fun t : ℝ =>
      (1 - (P.withStrengths (u * t) (v * t)).law c r a -
        Real.exp (-parRayAffineGap P c r u v a b t) +
        Real.exp (-2 * parRayAffineGap P c r u v a b t) -
        Real.exp (-3 * parRayAffineGap P c r u v a b t)) /
        (Real.exp (-parRayAffineGap P c r u v a b t)) ^ 4)
      atTop (nhds (-1)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t)
      atTop atTop := by
    simp only [parRayAffineGap]
    exact tendsto_atTop_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atTop_of_pos hgap).2 tendsto_id)
  have h := tendsto_one_sub_sigmoid_fourth_order_coefficient.comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- The explicit high-point diagonal has normalized fourth-order coefficient
`-1`. -/
theorem tendsto_one_sub_high_law_diagonal_fourth_order_coefficient :
    Tendsto (fun t : ℝ =>
      (1 - (strengthPar.withStrengths t t).law highPoint 1 true -
        Real.exp (-t) + Real.exp (-2 * t) - Real.exp (-3 * t)) /
        (Real.exp (-t)) ^ 4)
      atTop (nhds (-1)) := by
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1)] using
    tendsto_one_sub_sigmoid_fourth_order_coefficient

end SafeAgents.Constrained.ParRayFourthOrderRates

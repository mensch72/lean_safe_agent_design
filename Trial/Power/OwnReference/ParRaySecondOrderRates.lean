import Trial.Power.OwnReference.ParRayQuantitativeRates

/-!
# Second-order defect asymptotics on constrained-family strength rays

The merged quantitative ray bounds use `1 - sigmoid x ≤ exp (-x)`.
Here we retain the next term in the exponential expansion.  All the scalar
estimates are exact algebraic consequences of the definition of `sigmoid`.
-/

namespace SafeAgents.Constrained.ParRaySecondOrderRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-- The affine score gap whose sigmoid is the first action's probability on a
two-action fixed-ratio ray. -/
noncomputable def parRayAffineGap (P : Par) (c : ChoicePoint A) (r u v : ℝ)
    (a b : A) (t : ℝ) : ℝ :=
  t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
    (parRayResidual P c r a - parRayResidual P c r b)

/-- The exact sigmoid defect, with its first- and second-order exponential
terms separated from an explicit nonnegative cubic remainder. -/
theorem one_sub_sigmoid_eq_exp_sub_sq_add_cube_div (x : ℝ) :
    1 - Real.sigmoid x = Real.exp (-x) - (Real.exp (-x)) ^ 2 +
      (Real.exp (-x)) ^ 3 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def]
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Two-sided second-order bounds for the sigmoid defect.  The upper remainder
is cubic, so these bounds are strictly sharper than the first-order estimate
when the exponential defect is small. -/
theorem one_sub_sigmoid_second_order_bounds (x : ℝ) :
    Real.exp (-x) - (Real.exp (-x)) ^ 2 ≤ 1 - Real.sigmoid x ∧
      1 - Real.sigmoid x ≤ Real.exp (-x) - (Real.exp (-x)) ^ 2 +
        (Real.exp (-x)) ^ 3 := by
  rw [one_sub_sigmoid_eq_exp_sub_sq_add_cube_div]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-x) := by positivity
  constructor
  · have hnonneg : 0 ≤ (Real.exp (-x)) ^ 3 / (1 + Real.exp (-x)) :=
      (div_pos (pow_pos hq 3) hden).le
    linarith
  · have hdiv : (Real.exp (-x)) ^ 3 / (1 + Real.exp (-x)) ≤
        (Real.exp (-x)) ^ 3 := by
      rw [div_le_iff₀ hden]
      nlinarith [pow_pos hq 3]
    linarith

/-- The same second-order bounds with all powers written as exponentials. -/
theorem one_sub_sigmoid_second_order_exp_bounds (x : ℝ) :
    Real.exp (-x) - Real.exp (-2 * x) ≤ 1 - Real.sigmoid x ∧
      1 - Real.sigmoid x ≤ Real.exp (-x) - Real.exp (-2 * x) +
        Real.exp (-3 * x) := by
  have htwo : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
    rw [show -2 * x = -x + -x by ring, Real.exp_add]
    ring
  have hthree : Real.exp (-3 * x) = (Real.exp (-x)) ^ 3 := by
    rw [show -3 * x = -x + (-x + -x) by ring, Real.exp_add, Real.exp_add]
    ring
  rw [htwo, hthree]
  exact one_sub_sigmoid_second_order_bounds x

/-- The normalized second-order coefficient of the sigmoid defect is `-1`. -/
theorem tendsto_one_sub_sigmoid_sub_exp_div_exp_sq_atTop :
    Tendsto (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x)) / (Real.exp (-x)) ^ 2)
      atTop (nhds (-1)) := by
  have hfun : (fun x : ℝ =>
      (1 - Real.sigmoid x - Real.exp (-x)) / (Real.exp (-x)) ^ 2) =
      (fun x : ℝ => -((1 + Real.exp (-x))⁻¹)) := by
    funext x
    rw [one_sub_sigmoid_eq_exp_sub_sq_add_cube_div]
    have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv := hden.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simpa using hinv.neg

/-- Second-order exponential bounds for the defect on any two-action Par ray. -/
theorem one_sub_law_withStrengths_ray_two_second_order_exp_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) :
    Real.exp (-parRayAffineGap P c r u v a b t) -
        Real.exp (-2 * parRayAffineGap P c r u v a b t) ≤
      1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      Real.exp (-parRayAffineGap P c r u v a b t) -
        Real.exp (-2 * parRayAffineGap P c r u v a b t) +
        Real.exp (-3 * parRayAffineGap P c r u v a b t) := by
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact one_sub_sigmoid_second_order_exp_bounds _

/-- On a ray with a strictly positive slope gap, the normalized second-order
defect coefficient converges to `-1`.  The residual score only changes the
affine gap by a constant and therefore does not affect this limit. -/
theorem tendsto_one_sub_law_withStrengths_ray_two_sub_exp_div_exp_sq_atTop
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : 0 < parRaySlope P c r u v a - parRaySlope P c r u v b) :
    Tendsto (fun t : ℝ =>
      (1 - (P.withStrengths (u * t) (v * t)).law c r a -
        Real.exp (-parRayAffineGap P c r u v a b t)) /
        (Real.exp (-parRayAffineGap P c r u v a b t)) ^ 2)
      atTop (nhds (-1)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t)
      atTop atTop := by
    simp only [parRayAffineGap]
    exact tendsto_atTop_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atTop_of_pos hgap).2 tendsto_id)
  have h := tendsto_one_sub_sigmoid_sub_exp_div_exp_sq_atTop.comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- The explicit high-point diagonal has the same second-order bounds. -/
theorem one_sub_high_law_diagonal_second_order_exp_bounds (t : ℝ) :
    Real.exp (-t) - Real.exp (-2 * t) ≤
      1 - (strengthPar.withStrengths t t).law highPoint 1 true ∧
    1 - (strengthPar.withStrengths t t).law highPoint 1 true ≤
      Real.exp (-t) - Real.exp (-2 * t) + Real.exp (-3 * t) := by
  rw [high_law_true t t 1 (by norm_num)]
  exact one_sub_sigmoid_second_order_exp_bounds t

/-- On the explicit high-point diagonal, the normalized second-order defect
coefficient is exactly asymptotic to `-1`. -/
theorem tendsto_one_sub_high_law_diagonal_sub_exp_div_exp_sq_atTop :
    Tendsto (fun t : ℝ =>
      (1 - (strengthPar.withStrengths t t).law highPoint 1 true -
        Real.exp (-t)) / (Real.exp (-t)) ^ 2)
      atTop (nhds (-1)) := by
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1)] using
    tendsto_one_sub_sigmoid_sub_exp_div_exp_sq_atTop

end SafeAgents.Constrained.ParRaySecondOrderRates

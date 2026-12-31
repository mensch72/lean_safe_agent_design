import Trial.Power.OwnReference.ParRayAllOrderRates

/-!
# All-order asymptotics on two-action constrained-family strength rays

The scalar alternating sigmoid expansions are lifted here to an arbitrary
fixed-ratio `Par` strength ray on a two-action menu.  Besides the exact
expansion and consecutive-partial-sum bounds at every order, we identify the
normalized remainder limits on both positive and negative slope rays.
-/

namespace SafeAgents.Constrained.ParRayTwoActionAllOrderRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-- The exact all-order alternating expansion of the probability defect on a
two-action `Par` strength ray, with its explicit signed remainder. -/
theorem one_sub_law_withStrengths_ray_two_eq_alt_sum_add_remainder
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    1 - (P.withStrengths (u * t) (v * t)).law c r a =
      sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n +
        (-1 : ℝ) ^ n * (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) /
          (1 + Real.exp (-parRayAffineGap P c r u v a b t)) := by
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact one_sub_sigmoid_eq_alt_sum_add_remainder _ _

/-- At every order, the defect on a two-action `Par` ray lies between two
consecutive alternating partial sums. -/
theorem one_sub_law_withStrengths_ray_two_alt_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    min (sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n)
        (sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) (n + 1)) ≤
      1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      max (sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n)
        (sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) (n + 1)) := by
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact one_sub_sigmoid_alt_bounds _ _

/-- The mirror all-order bounds for the action probability itself, between
consecutive alternating partial sums in `exp` of the affine ray gap. -/
theorem law_withStrengths_ray_two_sigmoid_alt_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    min (sigmoidAltSum (parRayAffineGap P c r u v a b t) n)
        (sigmoidAltSum (parRayAffineGap P c r u v a b t) (n + 1)) ≤
      (P.withStrengths (u * t) (v * t)).law c r a ∧
    (P.withStrengths (u * t) (v * t)).law c r a ≤
      max (sigmoidAltSum (parRayAffineGap P c r u v a b t) n)
        (sigmoidAltSum (parRayAffineGap P c r u v a b t) (n + 1)) := by
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact sigmoid_alt_bounds _ _

/-- On a ray with strictly positive slope gap, the normalized `n`-th defect
remainder tends to `(-1)^n`.  The fixed residual score only translates the
affine gap and hence does not affect the limit. -/
theorem tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_atTop
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : 0 < parRaySlope P c r u v a - parRaySlope P c r u v b) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n) /
        (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t)
      atTop atTop := by
    simp only [parRayAffineGap]
    exact tendsto_atTop_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atTop_of_pos hgap).2 tendsto_id)
  have h := (tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- On a ray with strictly negative slope gap, the normalized `n`-th remainder
of the action probability tends to `(-1)^n` as the ray parameter tends to
`+∞`; the affine gap tends to `-∞`. -/
theorem tendsto_law_withStrengths_ray_two_alt_remainder_atTop_of_neg
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : parRaySlope P c r u v a - parRaySlope P c r u v b < 0) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((P.withStrengths (u * t) (v * t)).law c r a -
        sigmoidAltSum (parRayAffineGap P c r u v a b t) n) /
        (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t)
      atTop atBot := by
    simp only [parRayAffineGap]
    exact tendsto_atBot_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atBot_of_neg hgap).2 tendsto_id)
  have h := (tendsto_sigmoid_alt_remainder_div_exp_atBot n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [parRayAffineGap]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- The explicit high-point diagonal inherits the normalized all-order defect
remainder limit at every order. -/
theorem tendsto_one_sub_high_law_diagonal_alt_remainder (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((1 - (strengthPar.withStrengths t t).law highPoint 1 true) -
        sigmoidDefectAltSum t n) / (Real.exp (-t)) ^ (n + 1))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  simpa only [high_law_true _ _ 1 (by norm_num : (1 : ℝ) ≤ 1)] using
    (tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop n)

end SafeAgents.Constrained.ParRayTwoActionAllOrderRates

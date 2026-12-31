import Trial.Power.OwnReference.MiddleCubicThirdOrderStatics

/-!
# Fourth-order statics of the middle-cubic critical points

On the positive critical-discriminant domain, differentiating the merged
third-derivative formulas gives exact fourth derivatives of both critical
points.  Their separation is a constant multiple of the square root of the
critical discriminant, so it also has an exact fourth derivative and a fixed
sign.  These are fourth-order comparative statics in the quadratic coefficient
`B` of `t³ + A * t² + B * t + C`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics

open Filter
open scoped Topology
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicThirdOrderStatics

/-- Derivative of a real power of the affine critical discriminant. -/
lemma hasDerivAt_criticalDiscriminant_rpow {A B p : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    HasDerivAt (fun y : ℝ => (A ^ 2 - 3 * y) ^ p)
      (p * (A ^ 2 - 3 * B) ^ (p - 1) * (-3)) B := by
  have hinner : HasDerivAt (fun y : ℝ => A ^ 2 - 3 * y) (-3) B := by
    have h := (hasDerivAt_const B (A ^ 2)).sub
      ((hasDerivAt_id B).const_mul (3 : ℝ))
    convert h using 1
    · funext y
      simp [id]
    · ring
  have h := (Real.hasDerivAt_rpow_const (x := A ^ 2 - 3 * B) (p := p)
    (Or.inl hδ.ne')).comp B hinner
  convert h using 1 <;> simp [Function.comp_def]

/-- **Exact fourth derivative of the square-root critical discriminant.**
The formula is obtained by differentiating the merged third-derivative formula;
local congruence applies because the discriminant stays positive near `B`. -/
theorem iteratedDeriv_four_sqrt_criticalDiscriminant {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B =
      (-1215 / 16 : ℝ) * (A ^ 2 - 3 * B) ^ (-7 / 2 : ℝ) := by
  have hopen : IsOpen {y : ℝ | 0 < A ^ 2 - 3 * y} := by
    exact isOpen_lt continuous_const (by fun_prop)
  have hevent : iteratedDeriv 3 (fun y : ℝ => Real.sqrt (A ^ 2 - 3 * y)) =ᶠ[𝓝 B]
      (fun y : ℝ => (-81 / 8 : ℝ) * (A ^ 2 - 3 * y) ^ (-5 / 2 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hδ] with y hy
    exact iteratedDeriv_three_sqrt_criticalDiscriminant hy
  have hderiv := hasDerivAt_criticalDiscriminant_rpow
    (A := A) (B := B) (p := (-5 / 2 : ℝ)) hδ
  change iteratedDeriv (3 + 1) (fun y : ℝ => Real.sqrt (A ^ 2 - 3 * y)) B = _
  rw [iteratedDeriv_succ, hevent.deriv_eq, deriv_const_mul_field, hderiv.deriv]
  have hexp : (-5 / 2 : ℝ) - 1 = -7 / 2 := by norm_num
  rw [hexp]
  ring

/-- **Exact fourth-order static of the lower critical point.** -/
theorem iteratedDeriv_four_monicCubicLowerCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (monicCubicLowerCriticalPoint A) B =
      (405 / 16 : ℝ) * (A ^ 2 - 3 * B) ^ (-7 / 2 : ℝ) := by
  have hsqrt := iteratedDeriv_four_sqrt_criticalDiscriminant hδ
  unfold monicCubicLowerCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_sub (by norm_num : 0 < 4)]
  simp only [iteratedDeriv_neg]
  rw [hsqrt]
  ring

/-- **Exact fourth-order static of the upper critical point.** -/
theorem iteratedDeriv_four_monicCubicUpperCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (monicCubicUpperCriticalPoint A) B =
      (-405 / 16 : ℝ) * (A ^ 2 - 3 * B) ^ (-7 / 2 : ℝ) := by
  have hsqrt := iteratedDeriv_four_sqrt_criticalDiscriminant hδ
  unfold monicCubicUpperCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_add (by norm_num : 0 < 4)]
  rw [hsqrt]
  ring

/-- The lower critical point has strictly positive fourth derivative in `B`. -/
theorem iteratedDeriv_four_monicCubicLowerCriticalPoint_pos {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    0 < iteratedDeriv 4 (monicCubicLowerCriticalPoint A) B := by
  rw [iteratedDeriv_four_monicCubicLowerCriticalPoint hδ]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)

/-- The upper critical point has strictly negative fourth derivative in `B`. -/
theorem iteratedDeriv_four_monicCubicUpperCriticalPoint_neg {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (monicCubicUpperCriticalPoint A) B < 0 := by
  rw [iteratedDeriv_four_monicCubicUpperCriticalPoint hδ]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)

/-- Separation between the two critical points of a monic cubic. -/
noncomputable def monicCubicCriticalPointGap (A B : ℝ) : ℝ :=
  monicCubicUpperCriticalPoint A B - monicCubicLowerCriticalPoint A B

/-- The critical-point separation is two thirds of the square-root
discriminant. -/
theorem monicCubicCriticalPointGap_eq (A B : ℝ) :
    monicCubicCriticalPointGap A B =
      (2 / 3 : ℝ) * Real.sqrt (A ^ 2 - 3 * B) := by
  unfold monicCubicCriticalPointGap monicCubicUpperCriticalPoint
    monicCubicLowerCriticalPoint
  ring

/-- **Exact fourth-order static of the critical-point gap.** -/
theorem iteratedDeriv_four_monicCubicCriticalPointGap {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (monicCubicCriticalPointGap A) B =
      (-405 / 8 : ℝ) * (A ^ 2 - 3 * B) ^ (-7 / 2 : ℝ) := by
  have hfun : monicCubicCriticalPointGap A =
      fun B : ℝ => (2 / 3 : ℝ) * Real.sqrt (A ^ 2 - 3 * B) := by
    funext B
    exact monicCubicCriticalPointGap_eq A B
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_four_sqrt_criticalDiscriminant hδ]
  ring

/-- Increasing the quadratic coefficient has strictly negative fourth-order
effect on the separation of the critical points. -/
theorem iteratedDeriv_four_monicCubicCriticalPointGap_neg {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 4 (monicCubicCriticalPointGap A) B < 0 := by
  rw [iteratedDeriv_four_monicCubicCriticalPointGap hδ]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics

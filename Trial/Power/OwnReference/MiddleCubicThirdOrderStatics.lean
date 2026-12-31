import Trial.Power.OwnReference.StockOwnMiddleCubicSecondOrderStatics
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Third-order statics of the middle-cubic critical points

On the positive critical-discriminant domain, the critical points are smooth
functions of the linear coefficient.  Since the discriminant is affine in that
coefficient, the iterated-derivative chain rule gives their third derivatives
in closed form.  In particular, the lower critical point has strictly positive
third derivative and the upper critical point strictly negative third derivative.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicThirdOrderStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation

/-- The first derivative of the critical discriminant in the linear coefficient. -/
lemma deriv_criticalDiscriminant (A : ℝ) :
    deriv (fun B : ℝ => A ^ 2 - 3 * B) = fun _ => -3 := by
  funext B
  simp

/-- The second iterated derivative of the affine critical discriminant vanishes. -/
lemma iteratedDeriv_two_criticalDiscriminant (A : ℝ) :
    iteratedDeriv 2 (fun B : ℝ => A ^ 2 - 3 * B) = fun _ => 0 := by
  funext B
  change iteratedDeriv (1 + 1) (fun B : ℝ => A ^ 2 - 3 * B) B = 0
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp

/-- The third iterated derivative of the affine critical discriminant vanishes. -/
lemma iteratedDeriv_three_criticalDiscriminant (A : ℝ) :
    iteratedDeriv 3 (fun B : ℝ => A ^ 2 - 3 * B) = fun _ => 0 := by
  funext B
  change iteratedDeriv (2 + 1) (fun B : ℝ => A ^ 2 - 3 * B) B = 0
  rw [iteratedDeriv_succ, iteratedDeriv_two_criticalDiscriminant]
  simp

/-- The third iterated derivative of the square-root power function. -/
lemma iteratedDeriv_three_rpow_half (x : ℝ) :
    iteratedDeriv 3 (fun x : ℝ => x ^ (1 / 2 : ℝ)) x =
      (3 / 8 : ℝ) * x ^ (-5 / 2 : ℝ) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  norm_num [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub]

/-- The third iterated derivative of the square root of the critical discriminant. -/
lemma iteratedDeriv_three_sqrt_criticalDiscriminant {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 3 (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B =
      (-81 / 8 : ℝ) * (A ^ 2 - 3 * B) ^ (-5 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun B => A ^ 2 - 3 * B
  let g : ℝ → ℝ := fun x => x ^ (1 / 2 : ℝ)
  have hg : ContDiffAt ℝ 3 g (f B) :=
    Real.contDiffAt_rpow_const_of_ne hδ.ne'
  have hf : ContDiffAt ℝ 3 f B := by
    dsimp [f]
    fun_prop
  have hcomp := iteratedDeriv_comp_three hg hf
  dsimp [f, g] at hcomp
  rw [deriv_criticalDiscriminant, iteratedDeriv_two_criticalDiscriminant,
    iteratedDeriv_three_criticalDiscriminant] at hcomp
  simp only [mul_zero, add_zero, zero_mul] at hcomp
  rw [iteratedDeriv_three_rpow_half] at hcomp
  simp only [Function.comp_def, ← Real.sqrt_eq_rpow] at hcomp
  convert hcomp using 1
  ring

/-- Smoothness of the lower critical point on the positive-discriminant domain. -/
lemma contDiffAt_monicCubicLowerCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    ContDiffAt ℝ 3 (monicCubicLowerCriticalPoint A) B := by
  have hsqrt : ContDiffAt ℝ 3 (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B := by
    have h := (Real.contDiffAt_rpow_const_of_ne (n := 3)
      (p := (1 / 2 : ℝ)) hδ.ne').comp B (by fun_prop :
        ContDiffAt ℝ 3 (fun B : ℝ => A ^ 2 - 3 * B) B)
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using h
  unfold monicCubicLowerCriticalPoint
  fun_prop

/-- Smoothness of the upper critical point on the positive-discriminant domain. -/
lemma contDiffAt_monicCubicUpperCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    ContDiffAt ℝ 3 (monicCubicUpperCriticalPoint A) B := by
  have hsqrt : ContDiffAt ℝ 3 (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B := by
    have h := (Real.contDiffAt_rpow_const_of_ne (n := 3)
      (p := (1 / 2 : ℝ)) hδ.ne').comp B (by fun_prop :
        ContDiffAt ℝ 3 (fun B : ℝ => A ^ 2 - 3 * B) B)
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using h
  unfold monicCubicUpperCriticalPoint
  fun_prop

/-- **Exact third-order static of the lower critical point.**  In the linear
coefficient `B`, its third derivative is `27 / 8 * δ^(-5/2)`, where
`δ = A² - 3B > 0`. -/
theorem iteratedDeriv_three_monicCubicLowerCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 3 (monicCubicLowerCriticalPoint A) B =
      (27 / 8 : ℝ) * (A ^ 2 - 3 * B) ^ (-5 / 2 : ℝ) := by
  have hsqrt := iteratedDeriv_three_sqrt_criticalDiscriminant hδ
  unfold monicCubicLowerCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_sub (by norm_num : 0 < 3)]
  simp only [iteratedDeriv_neg]
  rw [hsqrt]
  ring

/-- **Exact third-order static of the upper critical point.**  In the linear
coefficient `B`, its third derivative is `-27 / 8 * δ^(-5/2)`, where
`δ = A² - 3B > 0`. -/
theorem iteratedDeriv_three_monicCubicUpperCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 3 (monicCubicUpperCriticalPoint A) B =
      (-27 / 8 : ℝ) * (A ^ 2 - 3 * B) ^ (-5 / 2 : ℝ) := by
  have hsqrt := iteratedDeriv_three_sqrt_criticalDiscriminant hδ
  unfold monicCubicUpperCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_add (by norm_num : 0 < 3)]
  rw [hsqrt]
  ring

/-- The lower critical point has strictly positive third derivative in the
linear coefficient throughout the positive-discriminant domain. -/
theorem iteratedDeriv_three_monicCubicLowerCriticalPoint_pos {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    0 < iteratedDeriv 3 (monicCubicLowerCriticalPoint A) B := by
  rw [iteratedDeriv_three_monicCubicLowerCriticalPoint hδ]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)

/-- The upper critical point has strictly negative third derivative in the
linear coefficient throughout the positive-discriminant domain. -/
theorem iteratedDeriv_three_monicCubicUpperCriticalPoint_neg {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 3 (monicCubicUpperCriticalPoint A) B < 0 := by
  rw [iteratedDeriv_three_monicCubicUpperCriticalPoint hδ]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hδ _)

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicThirdOrderStatics

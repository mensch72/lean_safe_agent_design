import Trial.Power.OwnReference.MiddleCubicFourthOrderStatics

/-!
# All-order statics of the middle-cubic critical points

On the positive critical-discriminant domain, the square-root part of the two
critical points of `t ^ 3 + A * t ^ 2 + B * t + C` has an explicit iterated
derivative of every order.  Its coefficients obey a first-order recursion;
they are strictly negative in every positive order, with the closed form
`-3^n (2n-3)!! / 2^n` (for `n ≥ 1`).  Consequently the lower critical point
has strictly positive derivatives of every positive order, the upper one has
strictly negative derivatives of every positive order, and the critical-point
gap has strictly negative derivatives of every positive order.  This extends
the merged first-, second-, third- and fourth-order critical-point statics to
all orders.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicAllOrderStatics

open Filter
open scoped Topology
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics

/-- Coefficients of the iterated derivatives of
`B ↦ Real.sqrt (A ^ 2 - 3 * B)`.  They satisfy
`c (n + 1) = c n * (1 / 2 - n) * (-3)`. -/
noncomputable def criticalSqrtDerivCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => criticalSqrtDerivCoeff n * ((1 / 2 : ℝ) - n) * (-3)

@[simp] lemma criticalSqrtDerivCoeff_zero : criticalSqrtDerivCoeff 0 = 1 := rfl

@[simp] lemma criticalSqrtDerivCoeff_succ (n : ℕ) :
    criticalSqrtDerivCoeff (n + 1) =
      criticalSqrtDerivCoeff n * ((1 / 2 : ℝ) - n) * (-3) := rfl

/-- Every positive-order coefficient is strictly negative. -/
theorem criticalSqrtDerivCoeff_succ_neg : ∀ n : ℕ,
    criticalSqrtDerivCoeff (n + 1) < 0
  | 0 => by norm_num [criticalSqrtDerivCoeff]
  | n + 1 => by
      have ih := criticalSqrtDerivCoeff_succ_neg n
      rw [criticalSqrtDerivCoeff_succ]
      have h₁ : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) < 0 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        linarith
      have hbracket : 0 < criticalSqrtDerivCoeff (n + 1) *
          ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
        mul_pos_of_neg_of_neg ih h₁
      exact mul_neg_of_pos_of_neg hbracket (by norm_num)

/-- Explicit double-factorial form of every coefficient of order at least two. -/
theorem criticalSqrtDerivCoeff_succ_succ (n : ℕ) :
    criticalSqrtDerivCoeff (n + 2) =
      -((3 : ℝ) ^ (n + 2)) * (Nat.doubleFactorial (2 * n + 1) : ℝ) /
        (2 : ℝ) ^ (n + 2) := by
  induction n with
  | zero => norm_num [criticalSqrtDerivCoeff, Nat.doubleFactorial]
  | succ n ih =>
      rw [show n.succ + 2 = (n + 2) + 1 by omega]
      rw [criticalSqrtDerivCoeff_succ (n + 2), ih]
      have hdf : Nat.doubleFactorial (2 * n.succ + 1) =
          (2 * n.succ + 1) * Nat.doubleFactorial (2 * n + 1) := by
        rw [show 2 * n.succ + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial]
      rw [hdf]
      have hlin : ((1 / 2 : ℝ) - ((n + 2 : ℕ) : ℝ)) =
          -((2 * (n : ℝ) + 3) / 2) := by
        push_cast; ring
      rw [hlin]
      have h3 : (3 : ℝ) ^ (n + 3) = 3 * (3 : ℝ) ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
        ring
      have h2 : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by
        rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
        ring
      rw [show n.succ + 2 = n + 3 by omega]
      rw [h3, h2]
      push_cast
      ring

/-- **All-order derivative of the square root of the critical discriminant.** -/
theorem iteratedDeriv_sqrt_criticalDiscriminant (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv n (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B =
      criticalSqrtDerivCoeff n *
        (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - (n : ℝ)) := by
  induction n generalizing B with
  | zero =>
      simp [criticalSqrtDerivCoeff, Real.sqrt_eq_rpow]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {y : ℝ | 0 < A ^ 2 - 3 * y} :=
        isOpen_lt continuous_const (by fun_prop)
      have hevent :
          iteratedDeriv n (fun y : ℝ => Real.sqrt (A ^ 2 - 3 * y)) =ᶠ[𝓝 B]
            fun y : ℝ => criticalSqrtDerivCoeff n *
              (A ^ 2 - 3 * y) ^ ((1 / 2 : ℝ) - (n : ℝ)) := by
        filter_upwards [hopen.mem_nhds hδ] with y hy
        exact ih hy
      rw [hevent.deriv_eq]
      have hderiv := (hasDerivAt_criticalDiscriminant_rpow
        (A := A) (B := B) (p := (1 / 2 : ℝ) - (n : ℝ)) hδ).const_mul
        (criticalSqrtDerivCoeff n)
      rw [hderiv.deriv]
      rw [criticalSqrtDerivCoeff_succ]
      have hexp : ((1 / 2 : ℝ) - (n : ℝ)) - 1 =
          (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp]
      ring

/-- **All-order derivative of the lower critical point in the linear coefficient.** -/
theorem iteratedDeriv_succ_monicCubicLowerCriticalPoint (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicLowerCriticalPoint A) B =
      (-(1 / 3 : ℝ)) * criticalSqrtDerivCoeff (n + 1) *
        (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  have hsqrt := iteratedDeriv_sqrt_criticalDiscriminant (n + 1) hδ
  unfold monicCubicLowerCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_sub (Nat.succ_pos n)]
  simp only [iteratedDeriv_neg]
  rw [hsqrt]
  ring

/-- **All-order derivative of the upper critical point in the linear coefficient.** -/
theorem iteratedDeriv_succ_monicCubicUpperCriticalPoint (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicUpperCriticalPoint A) B =
      (1 / 3 : ℝ) * criticalSqrtDerivCoeff (n + 1) *
        (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  have hsqrt := iteratedDeriv_sqrt_criticalDiscriminant (n + 1) hδ
  unfold monicCubicUpperCriticalPoint
  rw [iteratedDeriv_div_const, iteratedDeriv_const_add (Nat.succ_pos n)]
  rw [hsqrt]
  ring

/-- Every positive-order derivative of the lower critical point is strictly positive. -/
theorem iteratedDeriv_succ_monicCubicLowerCriticalPoint_pos (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    0 < iteratedDeriv (n + 1) (monicCubicLowerCriticalPoint A) B := by
  rw [iteratedDeriv_succ_monicCubicLowerCriticalPoint n hδ]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hpow : 0 < (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hδ _
  exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) hc) hpow

/-- Every positive-order derivative of the upper critical point is strictly negative. -/
theorem iteratedDeriv_succ_monicCubicUpperCriticalPoint_neg (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicUpperCriticalPoint A) B < 0 := by
  rw [iteratedDeriv_succ_monicCubicUpperCriticalPoint n hδ]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hpow : 0 < (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hδ _
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc) hpow

/-- **All-order derivative of the critical-point gap in the linear coefficient.** -/
theorem iteratedDeriv_succ_monicCubicCriticalPointGap (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicCriticalPointGap A) B =
      (2 / 3 : ℝ) * criticalSqrtDerivCoeff (n + 1) *
        (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
  have hgap : monicCubicCriticalPointGap A =
      fun B : ℝ => (2 / 3 : ℝ) * Real.sqrt (A ^ 2 - 3 * B) := by
    funext y
    exact monicCubicCriticalPointGap_eq A y
  rw [hgap, iteratedDeriv_const_mul_field,
    iteratedDeriv_sqrt_criticalDiscriminant (n + 1) hδ]
  ring

/-- Every positive-order derivative of the critical-point gap is strictly negative. -/
theorem iteratedDeriv_succ_monicCubicCriticalPointGap_neg (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicCriticalPointGap A) B < 0 := by
  rw [iteratedDeriv_succ_monicCubicCriticalPointGap n hδ]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hpow : 0 < (A ^ 2 - 3 * B) ^ ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hδ _
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc) hpow


/-- The positive-order derivatives of the lower critical point are strictly
increasing in the linear coefficient. -/
theorem iteratedDeriv_succ_monicCubicLowerCriticalPoint_strictMonoOn
    (n : ℕ) (A : ℝ) :
    StrictMonoOn (fun B : ℝ =>
        iteratedDeriv (n + 1) (monicCubicLowerCriticalPoint A) B)
      {B : ℝ | 0 < A ^ 2 - 3 * B} := by
  intro B₁ hB₁ B₂ hB₂ hlt
  dsimp only
  have hδ₂ : 0 < A ^ 2 - 3 * B₂ := hB₂
  have hδlt : A ^ 2 - 3 * B₂ < A ^ 2 - 3 * B₁ := by linarith
  have hp : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) < 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  have hpow := Real.rpow_lt_rpow_of_neg hδ₂ hδlt hp
  rw [iteratedDeriv_succ_monicCubicLowerCriticalPoint n hB₁,
    iteratedDeriv_succ_monicCubicLowerCriticalPoint n hB₂]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hcoeff : 0 < (-(1 / 3 : ℝ)) * criticalSqrtDerivCoeff (n + 1) :=
    mul_pos_of_neg_of_neg (by norm_num) hc
  exact mul_lt_mul_of_pos_left hpow hcoeff

/-- The positive-order derivatives of the upper critical point are strictly
decreasing in the linear coefficient. -/
theorem iteratedDeriv_succ_monicCubicUpperCriticalPoint_strictAntiOn
    (n : ℕ) (A : ℝ) :
    StrictAntiOn (fun B : ℝ =>
        iteratedDeriv (n + 1) (monicCubicUpperCriticalPoint A) B)
      {B : ℝ | 0 < A ^ 2 - 3 * B} := by
  intro B₁ hB₁ B₂ hB₂ hlt
  dsimp only
  have hδ₂ : 0 < A ^ 2 - 3 * B₂ := hB₂
  have hδlt : A ^ 2 - 3 * B₂ < A ^ 2 - 3 * B₁ := by linarith
  have hp : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) < 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  have hpow := Real.rpow_lt_rpow_of_neg hδ₂ hδlt hp
  rw [iteratedDeriv_succ_monicCubicUpperCriticalPoint n hB₁,
    iteratedDeriv_succ_monicCubicUpperCriticalPoint n hB₂]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hcoeff : (1 / 3 : ℝ) * criticalSqrtDerivCoeff (n + 1) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hc
  exact mul_lt_mul_of_neg_left hpow hcoeff

/-- The positive-order derivatives of the critical-point gap are strictly
decreasing in the linear coefficient. -/
theorem iteratedDeriv_succ_monicCubicCriticalPointGap_strictAntiOn
    (n : ℕ) (A : ℝ) :
    StrictAntiOn (fun B : ℝ =>
        iteratedDeriv (n + 1) (monicCubicCriticalPointGap A) B)
      {B : ℝ | 0 < A ^ 2 - 3 * B} := by
  intro B₁ hB₁ B₂ hB₂ hlt
  dsimp only
  have hδ₂ : 0 < A ^ 2 - 3 * B₂ := hB₂
  have hδlt : A ^ 2 - 3 * B₂ < A ^ 2 - 3 * B₁ := by linarith
  have hp : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) < 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    linarith
  have hpow := Real.rpow_lt_rpow_of_neg hδ₂ hδlt hp
  rw [iteratedDeriv_succ_monicCubicCriticalPointGap n hB₁,
    iteratedDeriv_succ_monicCubicCriticalPointGap n hB₂]
  have hc := criticalSqrtDerivCoeff_succ_neg n
  have hcoeff : (2 / 3 : ℝ) * criticalSqrtDerivCoeff (n + 1) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hc
  exact mul_lt_mul_of_neg_left hpow hcoeff

/-- Every positive-order derivative of the two critical points sums to zero:
the midpoint `-A / 3` is constant in the linear coefficient. -/
theorem iteratedDeriv_succ_monicCubicLower_add_upper (n : ℕ) {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv (n + 1) (monicCubicLowerCriticalPoint A) B +
        iteratedDeriv (n + 1) (monicCubicUpperCriticalPoint A) B = 0 := by
  rw [iteratedDeriv_succ_monicCubicLowerCriticalPoint n hδ,
    iteratedDeriv_succ_monicCubicUpperCriticalPoint n hδ]
  ring

/-- Exact fifth derivative of the square-root critical discriminant. -/
theorem iteratedDeriv_five_sqrt_criticalDiscriminant {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 5 (fun B : ℝ => Real.sqrt (A ^ 2 - 3 * B)) B =
      (-25515 / 32 : ℝ) * (A ^ 2 - 3 * B) ^ (-9 / 2 : ℝ) := by
  have h := iteratedDeriv_sqrt_criticalDiscriminant 5 hδ
  rw [h]
  norm_num [criticalSqrtDerivCoeff]

/-- Exact fifth-order static of the lower critical point. -/
theorem iteratedDeriv_five_monicCubicLowerCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 5 (monicCubicLowerCriticalPoint A) B =
      (8505 / 32 : ℝ) * (A ^ 2 - 3 * B) ^ (-9 / 2 : ℝ) := by
  have h := iteratedDeriv_succ_monicCubicLowerCriticalPoint 4 hδ
  rw [h]
  norm_num [criticalSqrtDerivCoeff]

/-- Exact fifth-order static of the upper critical point. -/
theorem iteratedDeriv_five_monicCubicUpperCriticalPoint {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 5 (monicCubicUpperCriticalPoint A) B =
      (-8505 / 32 : ℝ) * (A ^ 2 - 3 * B) ^ (-9 / 2 : ℝ) := by
  have h := iteratedDeriv_succ_monicCubicUpperCriticalPoint 4 hδ
  rw [h]
  norm_num [criticalSqrtDerivCoeff]

/-- Exact fifth-order static of the critical-point gap. -/
theorem iteratedDeriv_five_monicCubicCriticalPointGap {A B : ℝ}
    (hδ : 0 < A ^ 2 - 3 * B) :
    iteratedDeriv 5 (monicCubicCriticalPointGap A) B =
      (-8505 / 16 : ℝ) * (A ^ 2 - 3 * B) ^ (-9 / 2 : ℝ) := by
  have h := iteratedDeriv_succ_monicCubicCriticalPointGap 4 hδ
  rw [h]
  norm_num [criticalSqrtDerivCoeff]

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicAllOrderStatics

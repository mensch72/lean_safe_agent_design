import Trial.Power.OwnReference.ParRayAllOrderRates
import Trial.Power.OwnReference.ParRayFourthOrderRates
import Trial.Power.OwnReference.ParScoreSpaceRegularity

/-!
# All-order exponential asymptotics on two-action constrained strength rays

`ParRayAllOrderRates` gives all-order alternating expansions of the real
sigmoid and its defect, and `ParRayFourthOrderRates` lifts the fourth-order
bounds to two-action `Par` strength rays.  This file lifts the all-order
bounds and normalized remainder limits to two-action `Par` rays of arbitrary
order, including the mirror expansion of the law itself on negative-slope
rays, exact remainder-ratio identities, and the explicit high-point diagonal.
-/

namespace SafeAgents.Constrained.ParRayAllOrderRayBounds

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParRayQuantitativeRates
open SafeAgents.Constrained.ParRaySecondOrderRates
open SafeAgents.Constrained.ParRayThirdOrderRates
open SafeAgents.Constrained.ParRayAllOrderRates
open SafeAgents.Constrained.ParMonotonicity
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-! ### Scalar all-order refinements -/

/-- One-step recurrence of the alternating partial sums of the sigmoid
defect. -/
theorem sigmoidDefectAltSum_succ (x : ℝ) (n : ℕ) :
    sigmoidDefectAltSum x (n + 1) =
      sigmoidDefectAltSum x n + (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) := by
  simp [sigmoidDefectAltSum, Finset.sum_range_succ]

/-- One-step recurrence of the alternating partial sums of the sigmoid. -/
theorem sigmoidAltSum_succ (x : ℝ) (n : ℕ) :
    sigmoidAltSum x (n + 1) =
      sigmoidAltSum x n + (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) := by
  simp [sigmoidAltSum, Finset.sum_range_succ]

/-- For even order the defect lies between the `n`-th and `(n + 1)`-st
alternating partial sums, with the lower bound at `n`. -/
theorem one_sub_sigmoid_alt_sum_bounds_of_even {x : ℝ} {n : ℕ} (hn : Even n) :
    sigmoidDefectAltSum x n ≤ 1 - Real.sigmoid x ∧
      1 - Real.sigmoid x ≤ sigmoidDefectAltSum x (n + 1) := by
  have hsign : (-1 : ℝ) ^ n = 1 := hn.neg_one_pow
  have hy : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
      (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
    have h0 : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
      simpa [sigmoidDefectAltSum] using h
    rw [h0, hsign]
    ring
  have hstep : sigmoidDefectAltSum x (n + 1) = sigmoidDefectAltSum x n +
      (Real.exp (-x)) ^ (n + 1) := by
    rw [sigmoidDefectAltSum_succ, hsign]
    ring
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have hnonneg : 0 ≤ (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    positivity
  have hle : (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) ≤
      (Real.exp (-x)) ^ (n + 1) := by
    rw [div_le_iff₀ h1q]
    have hpos : 0 < (Real.exp (-x)) ^ (n + 1) * Real.exp (-x) := by positivity
    nlinarith
  rw [hstep, hy]
  exact ⟨le_add_of_nonneg_right hnonneg, by linarith [hle]⟩

/-- For odd order the defect lies between the `(n + 1)`-st and `n`-th
alternating partial sums, with the lower bound at `n + 1`. -/
theorem one_sub_sigmoid_alt_sum_bounds_of_odd {x : ℝ} {n : ℕ} (hn : Odd n) :
    sigmoidDefectAltSum x (n + 1) ≤ 1 - Real.sigmoid x ∧
      1 - Real.sigmoid x ≤ sigmoidDefectAltSum x n := by
  have hsign : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
  have hy : 1 - Real.sigmoid x = sigmoidDefectAltSum x n -
      (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
    have h0 : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
      simpa [sigmoidDefectAltSum] using h
    rw [h0, hsign]
    ring
  have hstep : sigmoidDefectAltSum x (n + 1) = sigmoidDefectAltSum x n -
      (Real.exp (-x)) ^ (n + 1) := by
    rw [sigmoidDefectAltSum_succ, hsign]
    ring
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  have hnonneg : 0 ≤ (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    positivity
  have hle : (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) ≤
      (Real.exp (-x)) ^ (n + 1) := by
    rw [div_le_iff₀ h1q]
    have hpos : 0 < (Real.exp (-x)) ^ (n + 1) * Real.exp (-x) := by positivity
    nlinarith
  rw [hstep, hy]
  exact ⟨sub_le_sub_left hle _, sub_le_self _ hnonneg⟩

/-- For even order the sigmoid lies between the `n`-th and `(n + 1)`-st
alternating partial sums in `exp x`. -/
theorem sigmoid_alt_sum_bounds_of_even {x : ℝ} {n : ℕ} (hn : Even n) :
    sigmoidAltSum x n ≤ Real.sigmoid x ∧
      Real.sigmoid x ≤ sigmoidAltSum x (n + 1) := by
  have hsign : (-1 : ℝ) ^ n = 1 := hn.neg_one_pow
  have hy : Real.sigmoid x = sigmoidAltSum x n +
      (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    have h := sigmoid_eq_alt_sum_add_remainder x n
    have h0 : Real.sigmoid x = sigmoidAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
      simpa [sigmoidAltSum] using h
    rw [h0, hsign]
    ring
  have hstep : sigmoidAltSum x (n + 1) = sigmoidAltSum x n +
      (Real.exp x) ^ (n + 1) := by
    rw [sigmoidAltSum_succ, hsign]
    ring
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h1p : 0 < 1 + Real.exp x := by positivity
  have hnonneg : 0 ≤ (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by positivity
  have hle : (Real.exp x) ^ (n + 1) / (1 + Real.exp x) ≤
      (Real.exp x) ^ (n + 1) := by
    rw [div_le_iff₀ h1p]
    have hpos : 0 < (Real.exp x) ^ (n + 1) * Real.exp x := by positivity
    nlinarith
  rw [hstep, hy]
  exact ⟨le_add_of_nonneg_right hnonneg, by linarith [hle]⟩

/-- For odd order the sigmoid lies between the `(n + 1)`-st and `n`-th
alternating partial sums in `exp x`. -/
theorem sigmoid_alt_sum_bounds_of_odd {x : ℝ} {n : ℕ} (hn : Odd n) :
    sigmoidAltSum x (n + 1) ≤ Real.sigmoid x ∧
      Real.sigmoid x ≤ sigmoidAltSum x n := by
  have hsign : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
  have hy : Real.sigmoid x = sigmoidAltSum x n -
      (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    have h := sigmoid_eq_alt_sum_add_remainder x n
    have h0 : Real.sigmoid x = sigmoidAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
      simpa [sigmoidAltSum] using h
    rw [h0, hsign]
    ring
  have hstep : sigmoidAltSum x (n + 1) = sigmoidAltSum x n -
      (Real.exp x) ^ (n + 1) := by
    rw [sigmoidAltSum_succ, hsign]
    ring
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h1p : 0 < 1 + Real.exp x := by positivity
  have hnonneg : 0 ≤ (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by positivity
  have hle : (Real.exp x) ^ (n + 1) / (1 + Real.exp x) ≤
      (Real.exp x) ^ (n + 1) := by
    rw [div_le_iff₀ h1p]
    have hpos : 0 < (Real.exp x) ^ (n + 1) * Real.exp x := by positivity
    nlinarith
  rw [hstep, hy]
  exact ⟨sub_le_sub_left hle _, sub_le_self _ hnonneg⟩

/-- Absolute all-order error bound for the alternating expansion of the
sigmoid defect: the remainder is bounded by the next exponential. -/
theorem abs_one_sub_sigmoid_sub_altSum_le (x : ℝ) (n : ℕ) :
    |(1 - Real.sigmoid x) - sigmoidDefectAltSum x n| ≤
      (Real.exp (-x)) ^ (n + 1) := by
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
  have hy : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    simpa [sigmoidDefectAltSum] using h
  have hdiff : (1 - Real.sigmoid x) - sigmoidDefectAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    rw [hy]
    ring
  rw [hdiff]
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h1q : 0 < 1 + Real.exp (-x) := by positivity
  rw [abs_div, abs_mul, abs_of_pos h1q]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [hsign, one_mul, abs_of_pos (pow_pos hq (n + 1))]
  rw [div_le_iff₀ h1q]
  have hpos : 0 < (Real.exp (-x)) ^ (n + 1) * Real.exp (-x) := by positivity
  nlinarith

/-- Absolute all-order error bound for the alternating expansion of the
sigmoid itself. -/
theorem abs_sigmoid_sub_altSum_le (x : ℝ) (n : ℕ) :
    |Real.sigmoid x - sigmoidAltSum x n| ≤ (Real.exp x) ^ (n + 1) := by
  have h := sigmoid_eq_alt_sum_add_remainder x n
  have hy : Real.sigmoid x = sigmoidAltSum x n +
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    simpa [sigmoidAltSum] using h
  have hdiff : Real.sigmoid x - sigmoidAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    rw [hy]
    ring
  rw [hdiff]
  have hp : 0 < Real.exp x := Real.exp_pos _
  have h1p : 0 < 1 + Real.exp x := by positivity
  rw [abs_div, abs_mul, abs_of_pos h1p]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by simp
  rw [hsign, one_mul, abs_of_pos (pow_pos hp (n + 1))]
  rw [div_le_iff₀ h1p]
  have hpos : 0 < (Real.exp x) ^ (n + 1) * Real.exp x := by positivity
  nlinarith

/-- The normalized alternating remainder of the sigmoid defect has the
second-order expansion `(-1)^n / (1 + exp (-x)) = (-1)^n + O (exp (-x))`. -/
theorem tendsto_one_sub_sigmoid_alt_remainder_second_order_atTop (n : ℕ) :
    Tendsto (fun x : ℝ =>
      (((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
          (Real.exp (-x)) ^ (n + 1) - (-1 : ℝ) ^ n) / Real.exp (-x))
      atTop (nhds (-((-1 : ℝ) ^ n))) := by
  have hfun : (fun x : ℝ =>
      (((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) /
          (Real.exp (-x)) ^ (n + 1) - (-1 : ℝ) ^ n) / Real.exp (-x)) =
      (fun x : ℝ => -((-1 : ℝ) ^ n) * (1 + Real.exp (-x))⁻¹) := by
    funext x
    have h := one_sub_sigmoid_eq_alt_sum_add_remainder x n
    have hy : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
      simpa [sigmoidDefectAltSum] using h
    rw [hy]
    have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have hinv := hden.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simpa using hinv.const_mul (-((-1 : ℝ) ^ n))

/-- Mirror second-order expansion of the normalized alternating remainder
of the sigmoid at `-∞`. -/
theorem tendsto_sigmoid_alt_remainder_second_order_atBot (n : ℕ) :
    Tendsto (fun x : ℝ =>
      (((Real.sigmoid x - sigmoidAltSum x n) /
          (Real.exp x) ^ (n + 1) - (-1 : ℝ) ^ n) / Real.exp x))
      atBot (nhds (-((-1 : ℝ) ^ n))) := by
  have hfun : (fun x : ℝ =>
      (((Real.sigmoid x - sigmoidAltSum x n) /
          (Real.exp x) ^ (n + 1) - (-1 : ℝ) ^ n) / Real.exp x)) =
      (fun x : ℝ => -((-1 : ℝ) ^ n) * (1 + Real.exp x)⁻¹) := by
    funext x
    have h := sigmoid_eq_alt_sum_add_remainder x n
    have hy : Real.sigmoid x = sigmoidAltSum x n +
        (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
      simpa [sigmoidAltSum] using h
    rw [hy]
    have hp : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
    have h1p : 1 + Real.exp x ≠ 0 := by positivity
    field_simp
    ring
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp x) atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  have hinv := hden.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
  simpa using hinv.const_mul (-((-1 : ℝ) ^ n))


/-! ### Two-action `Par` strength rays: defect expansion -/

/-- The `n`-term alternating expansion of the two-action ray defect in
`exp (-gap)`, where `gap` is the affine score gap. -/
noncomputable def parRayDefectAltSum (P : Par) (c : ChoicePoint A) (r u v : ℝ)
    (a b : A) (t : ℝ) (n : ℕ) : ℝ :=
  sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n

/-- The `n`-term alternating expansion of the two-action ray probability in
`exp gap`. -/
noncomputable def parRayLawAltSum (P : Par) (c : ChoicePoint A) (r u v : ℝ)
    (a b : A) (t : ℝ) (n : ℕ) : ℝ :=
  sigmoidAltSum (parRayAffineGap P c r u v a b t) n

/-- Exact all-order alternating expansion of the two-action ray defect with
signed remainder, on any strength ray. -/
theorem one_sub_law_withStrengths_ray_two_eq_altSum_add_remainder
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    1 - (P.withStrengths (u * t) (v * t)).law c r a =
      parRayDefectAltSum P c r u v a b t n +
        (-1 : ℝ) ^ n *
          (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) /
            (1 + Real.exp (-parRayAffineGap P c r u v a b t)) := by
  have h := one_sub_sigmoid_eq_alt_sum_add_remainder
    (parRayAffineGap P c r u v a b t) n
  have h0 : 1 - Real.sigmoid (parRayAffineGap P c r u v a b t) =
      sigmoidDefectAltSum (parRayAffineGap P c r u v a b t) n +
        (-1 : ℝ) ^ n *
          (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) /
            (1 + Real.exp (-parRayAffineGap P c r u v a b t)) := by
    simpa [sigmoidDefectAltSum] using h
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact h0

/-- Two-sided all-order bounds for the two-action Rayleigh defect: it lies
between two consecutive alternating partial sums. -/
theorem one_sub_law_withStrengths_ray_two_all_order_exp_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    min (parRayDefectAltSum P c r u v a b t n)
        (parRayDefectAltSum P c r u v a b t (n + 1)) ≤
      1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      max (parRayDefectAltSum P c r u v a b t n)
        (parRayDefectAltSum P c r u v a b t (n + 1)) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayDefectAltSum, parRayAffineGap] using
    one_sub_sigmoid_alt_bounds (parRayAffineGap P c r u v a b t) n

/-- Even-order two-sided bounds for the two-action ray defect. -/
theorem one_sub_law_withStrengths_ray_two_alt_sum_bounds_of_even
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) {n : ℕ} (hn : Even n) :
    parRayDefectAltSum P c r u v a b t n ≤
        1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
      1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
        parRayDefectAltSum P c r u v a b t (n + 1) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayDefectAltSum, parRayAffineGap] using
    one_sub_sigmoid_alt_sum_bounds_of_even (x := parRayAffineGap P c r u v a b t) hn

/-- Odd-order two-sided bounds for the two-action ray defect. -/
theorem one_sub_law_withStrengths_ray_two_alt_sum_bounds_of_odd
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) {n : ℕ} (hn : Odd n) :
    parRayDefectAltSum P c r u v a b t (n + 1) ≤
        1 - (P.withStrengths (u * t) (v * t)).law c r a ∧
      1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
        parRayDefectAltSum P c r u v a b t n := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayDefectAltSum, parRayAffineGap] using
    one_sub_sigmoid_alt_sum_bounds_of_odd (x := parRayAffineGap P c r u v a b t) hn

/-- Absolute all-order error bound for the alternating expansion of the
two-action ray defect. -/
theorem abs_one_sub_law_withStrengths_ray_two_sub_altSum_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    |(1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        parRayDefectAltSum P c r u v a b t n| ≤
      (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayDefectAltSum, parRayAffineGap] using
    abs_one_sub_sigmoid_sub_altSum_le (parRayAffineGap P c r u v a b t) n

/-- Exact normalized remainder quotient for the two-action ray defect. -/
theorem one_sub_law_withStrengths_ray_two_alt_remainder_div_exp_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    ((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        parRayDefectAltSum P c r u v a b t n) /
      (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) =
    (-1 : ℝ) ^ n / (1 + Real.exp (-parRayAffineGap P c r u v a b t)) := by
  rw [one_sub_law_withStrengths_ray_two_eq_altSum_add_remainder
    P hbeta hab hm r u v t n]
  have hq : Real.exp (-parRayAffineGap P c r u v a b t) ≠ 0 :=
    (Real.exp_pos _).ne'
  have h1q : 1 + Real.exp (-parRayAffineGap P c r u v a b t) ≠ 0 := by positivity
  field_simp
  ring

/-- On a ray with strictly positive slope gap, the normalized `n`-th
alternating remainder of the defect converges to `(-1)^n`. -/
theorem tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_div_exp
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : 0 < parRaySlope P c r u v a - parRaySlope P c r u v b) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        parRayDefectAltSum P c r u v a b t n) /
      (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t) atTop atTop := by
    simp only [parRayAffineGap]
    exact tendsto_atTop_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atTop_of_pos hgap).2 tendsto_id)
  have h := (tendsto_one_sub_sigmoid_alt_remainder_div_exp_atTop n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- On a ray with strictly positive slope gap, the normalized `n`-th
alternating remainder of the defect has a second-order expansion with next
coefficient `-(-1)^n`. -/
theorem tendsto_one_sub_law_withStrengths_ray_two_alt_remainder_second_order
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : 0 < parRaySlope P c r u v a - parRaySlope P c r u v b) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
          parRayDefectAltSum P c r u v a b t n) /
        (Real.exp (-parRayAffineGap P c r u v a b t)) ^ (n + 1) -
          (-1 : ℝ) ^ n) / Real.exp (-parRayAffineGap P c r u v a b t))
      atTop (nhds (-((-1 : ℝ) ^ n))) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t) atTop atTop := by
    simp only [parRayAffineGap]
    exact tendsto_atTop_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      ((tendsto_mul_const_atTop_of_pos hgap).2 tendsto_id)
  have h := (tendsto_one_sub_sigmoid_alt_remainder_second_order_atTop n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- Scalar exact ratio of consecutive alternating remainders of the sigmoid
defect. -/
theorem one_sub_sigmoid_alt_remainder_ratio (x : ℝ) (n : ℕ) :
    ((1 - Real.sigmoid x) - sigmoidDefectAltSum x (n + 1)) /
        ((1 - Real.sigmoid x) - sigmoidDefectAltSum x n) =
      -Real.exp (-x) := by
  have h0 := one_sub_sigmoid_eq_alt_sum_add_remainder x n
  have h1 := one_sub_sigmoid_eq_alt_sum_add_remainder x (n + 1)
  have hy0 : 1 - Real.sigmoid x = sigmoidDefectAltSum x n +
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    simpa [sigmoidDefectAltSum] using h0
  have hy1 : 1 - Real.sigmoid x = sigmoidDefectAltSum x (n + 1) +
      (-1 : ℝ) ^ (n + 1) * (Real.exp (-x)) ^ (n + 2) /
        (1 + Real.exp (-x)) := by
    simpa [sigmoidDefectAltSum] using h1
  have hR0 : (1 - Real.sigmoid x) - sigmoidDefectAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp (-x)) ^ (n + 1) / (1 + Real.exp (-x)) := by
    rw [hy0]; ring
  have hR1 : (1 - Real.sigmoid x) - sigmoidDefectAltSum x (n + 1) =
      (-1 : ℝ) ^ (n + 1) * (Real.exp (-x)) ^ (n + 2) /
        (1 + Real.exp (-x)) := by
    rw [hy1]; ring
  rw [hR0, hR1, pow_succ (-1 : ℝ) n, pow_succ (Real.exp (-x)) (n + 1)]
  have hq : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  have h1q : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

/-- Exact ratio of consecutive alternating remainders of the two-action ray
defect is `- exp (-gap)`. -/
theorem one_sub_law_withStrengths_ray_two_alt_remainder_ratio
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    ((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        parRayDefectAltSum P c r u v a b t (n + 1)) /
      ((1 - (P.withStrengths (u * t) (v * t)).law c r a) -
        parRayDefectAltSum P c r u v a b t n) =
      -Real.exp (-parRayAffineGap P c r u v a b t) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayDefectAltSum, parRayAffineGap] using
    one_sub_sigmoid_alt_remainder_ratio (parRayAffineGap P c r u v a b t) n

/-- On a ray whose slope gap vanishes, the finite-time two-action law is
constant in `t` and equals the sigmoid of the residual-score gap. -/
theorem law_withStrengths_ray_two_of_zero_slope_gap
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ)
    (hzero : parRaySlope P c r u v a - parRaySlope P c r u v b = 0) :
    (P.withStrengths (u * t) (v * t)).law c r a =
      Real.sigmoid (parRayResidual P c r a - parRayResidual P c r b) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simp [parRayAffineGap, hzero]


/-! ### Two-action `Par` strength rays: law expansion on negative rays -/

/-- Exact all-order alternating expansion of the two-action ray probability
in `exp gap`. -/
theorem law_withStrengths_ray_two_eq_altSum_add_remainder
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    (P.withStrengths (u * t) (v * t)).law c r a =
      parRayLawAltSum P c r u v a b t n +
        (-1 : ℝ) ^ n *
          (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1) /
            (1 + Real.exp (parRayAffineGap P c r u v a b t)) := by
  have h := sigmoid_eq_alt_sum_add_remainder (parRayAffineGap P c r u v a b t) n
  have h0 : Real.sigmoid (parRayAffineGap P c r u v a b t) =
      sigmoidAltSum (parRayAffineGap P c r u v a b t) n +
        (-1 : ℝ) ^ n *
          (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1) /
            (1 + Real.exp (parRayAffineGap P c r u v a b t)) := by
    simpa [sigmoidAltSum] using h
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact h0

/-- Two-sided all-order bounds for the two-action ray probability. -/
theorem law_withStrengths_ray_two_all_order_exp_bounds
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    min (parRayLawAltSum P c r u v a b t n)
        (parRayLawAltSum P c r u v a b t (n + 1)) ≤
      (P.withStrengths (u * t) (v * t)).law c r a ∧
    (P.withStrengths (u * t) (v * t)).law c r a ≤
      max (parRayLawAltSum P c r u v a b t n)
        (parRayLawAltSum P c r u v a b t (n + 1)) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayLawAltSum, parRayAffineGap] using
    sigmoid_alt_bounds (parRayAffineGap P c r u v a b t) n

/-- Even-order two-sided bounds for the two-action ray probability. -/
theorem law_withStrengths_ray_two_alt_sum_bounds_of_even
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) {n : ℕ} (hn : Even n) :
    parRayLawAltSum P c r u v a b t n ≤
        (P.withStrengths (u * t) (v * t)).law c r a ∧
      (P.withStrengths (u * t) (v * t)).law c r a ≤
        parRayLawAltSum P c r u v a b t (n + 1) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayLawAltSum, parRayAffineGap] using
    sigmoid_alt_sum_bounds_of_even (x := parRayAffineGap P c r u v a b t) hn

/-- Odd-order two-sided bounds for the two-action ray probability. -/
theorem law_withStrengths_ray_two_alt_sum_bounds_of_odd
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) {n : ℕ} (hn : Odd n) :
    parRayLawAltSum P c r u v a b t (n + 1) ≤
        (P.withStrengths (u * t) (v * t)).law c r a ∧
      (P.withStrengths (u * t) (v * t)).law c r a ≤
        parRayLawAltSum P c r u v a b t n := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayLawAltSum, parRayAffineGap] using
    sigmoid_alt_sum_bounds_of_odd (x := parRayAffineGap P c r u v a b t) hn

/-- Absolute all-order error bound for the alternating expansion of the
two-action ray probability. -/
theorem abs_law_withStrengths_ray_two_sub_altSum_le
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    |(P.withStrengths (u * t) (v * t)).law c r a -
        parRayLawAltSum P c r u v a b t n| ≤
      (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayLawAltSum, parRayAffineGap] using
    abs_sigmoid_sub_altSum_le (parRayAffineGap P c r u v a b t) n

/-- Exact normalized remainder quotient for the two-action ray probability. -/
theorem law_withStrengths_ray_two_alt_remainder_div_exp_eq
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    ((P.withStrengths (u * t) (v * t)).law c r a -
        parRayLawAltSum P c r u v a b t n) /
      (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1) =
    (-1 : ℝ) ^ n / (1 + Real.exp (parRayAffineGap P c r u v a b t)) := by
  rw [law_withStrengths_ray_two_eq_altSum_add_remainder P hbeta hab hm r u v t n]
  have hp : Real.exp (parRayAffineGap P c r u v a b t) ≠ 0 :=
    (Real.exp_pos _).ne'
  have h1p : 1 + Real.exp (parRayAffineGap P c r u v a b t) ≠ 0 := by positivity
  field_simp
  ring

/-- Scalar exact ratio of consecutive alternating remainders of the sigmoid. -/
theorem sigmoid_alt_remainder_ratio (x : ℝ) (n : ℕ) :
    (Real.sigmoid x - sigmoidAltSum x (n + 1)) /
        (Real.sigmoid x - sigmoidAltSum x n) =
      -Real.exp x := by
  have h0 := sigmoid_eq_alt_sum_add_remainder x n
  have h1 := sigmoid_eq_alt_sum_add_remainder x (n + 1)
  have hy0 : Real.sigmoid x = sigmoidAltSum x n +
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    simpa [sigmoidAltSum] using h0
  have hy1 : Real.sigmoid x = sigmoidAltSum x (n + 1) +
      (-1 : ℝ) ^ (n + 1) * (Real.exp x) ^ (n + 2) / (1 + Real.exp x) := by
    simpa [sigmoidAltSum] using h1
  have hR0 : Real.sigmoid x - sigmoidAltSum x n =
      (-1 : ℝ) ^ n * (Real.exp x) ^ (n + 1) / (1 + Real.exp x) := by
    rw [hy0]; ring
  have hR1 : Real.sigmoid x - sigmoidAltSum x (n + 1) =
      (-1 : ℝ) ^ (n + 1) * (Real.exp x) ^ (n + 2) / (1 + Real.exp x) := by
    rw [hy1]; ring
  rw [hR0, hR1, pow_succ (-1 : ℝ) n, pow_succ (Real.exp x) (n + 1)]
  have hp : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  have h1p : 1 + Real.exp x ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp

/-- Exact ratio of consecutive alternating remainders of the two-action ray
probability is `- exp gap`. -/
theorem law_withStrengths_ray_two_alt_remainder_ratio
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v t : ℝ) (n : ℕ) :
    ((P.withStrengths (u * t) (v * t)).law c r a -
        parRayLawAltSum P c r u v a b t (n + 1)) /
      ((P.withStrengths (u * t) (v * t)).law c r a -
        parRayLawAltSum P c r u v a b t n) =
      -Real.exp (parRayAffineGap P c r u v a b t) := by
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  simpa only [parRayLawAltSum, parRayAffineGap] using
    sigmoid_alt_remainder_ratio (parRayAffineGap P c r u v a b t) n

/-- On a ray with strictly negative slope gap, the normalized `n`-th
alternating remainder of the law in `exp gap` converges to `(-1)^n`. -/
theorem tendsto_law_withStrengths_ray_two_alt_remainder_div_exp_atBot
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : parRaySlope P c r u v a - parRaySlope P c r u v b < 0) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      ((P.withStrengths (u * t) (v * t)).law c r a -
        parRayLawAltSum P c r u v a b t n) /
      (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1))
      atTop (nhds ((-1 : ℝ) ^ n)) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t) atTop atBot := by
    simp only [parRayAffineGap]
    exact tendsto_atBot_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      (tendsto_id.atTop_mul_const_of_neg hgap)
  have h := (tendsto_sigmoid_alt_remainder_div_exp_atBot n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

/-- On a ray with strictly negative slope gap, the normalized `n`-th
alternating remainder of the law in `exp gap` has second-order coefficient
`-(-1)^n`. -/
theorem tendsto_law_withStrengths_ray_two_alt_remainder_second_order_atBot
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ)
    (hgap : parRaySlope P c r u v a - parRaySlope P c r u v b < 0) (n : ℕ) :
    Tendsto (fun t : ℝ =>
      (((P.withStrengths (u * t) (v * t)).law c r a -
          parRayLawAltSum P c r u v a b t n) /
        (Real.exp (parRayAffineGap P c r u v a b t)) ^ (n + 1) -
          (-1 : ℝ) ^ n) / Real.exp (parRayAffineGap P c r u v a b t))
      atTop (nhds (-((-1 : ℝ) ^ n))) := by
  have hlin : Tendsto (fun t : ℝ => parRayAffineGap P c r u v a b t) atTop atBot := by
    simp only [parRayAffineGap]
    exact tendsto_atBot_add_const_right atTop
      (parRayResidual P c r a - parRayResidual P c r b)
      (tendsto_id.atTop_mul_const_of_neg hgap)
  have h := (tendsto_sigmoid_alt_remainder_second_order_atBot n).comp hlin
  apply h.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply]
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  rfl

end SafeAgents.Constrained.ParRayAllOrderRayBounds

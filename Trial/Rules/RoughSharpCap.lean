import Trial.Rules.RoughRationalTwoAction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A sharp rational cap for the two-action scalar coefficients

The quotient identity for `pairU` is estimated after putting
`x = -t * log w`.  The logarithmic-mean inequality
`2 * (1 - w) ≤ (1 + w) * (-log w)` reduces the resulting estimate to two
one-variable exponential endpoints.  Degree-four Taylor bounds and explicit
sum-of-squares certificates prove both endpoints.  The resulting cap `9 / 7`
is strictly smaller than the previous rational cap `39 / 25`.
-/

namespace SafeAgents.Rough.SharpCap

open scoped Real

/-- The degree-four Taylor lower bound for the exponential on nonnegative reals. -/
lemma quartic_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- The first endpoint polynomial, with an exact sum-of-squares certificate. -/
lemma endpoint_zero_poly (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 60 * x + 48 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 4), sq_nonneg (x - 11 / 8)]

/-- The second endpoint polynomial, with an exact sum-of-squares certificate. -/
lemma endpoint_one_poly (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 144 * x + 240 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 12), sq_nonneg (x - 3 / 2)]

/-- The endpoint obtained when the coefficient of `w` is nonnegative. -/
lemma endpoint_zero_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 1 - (7 / 2 : ℝ) * x := by
  have h := quartic_le_exp hx
  have hp := endpoint_zero_poly x
  nlinarith

/-- The endpoint obtained when the coefficient of `w` is negative. -/
lemma endpoint_one_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 9 + 8 * Real.exp (-x) - 7 * x := by
  have h := quartic_le_exp hx
  have hp := endpoint_one_poly x
  have he := Real.exp_pos (-x)
  nlinarith

/-- The logarithmic-mean/arithmetic-mean inequality, in a division-free form. -/
lemma two_mul_one_sub_le_one_add_mul_neg_log {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    2 * (1 - w) ≤ (1 + w) * (-Real.log w) := by
  by_cases h : w = 1
  · subst w
    norm_num
  have hwlt : w < 1 := lt_of_le_of_ne hw1 h
  let u := (1 - w) / (1 + w)
  have hden : 0 < 1 + w := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]
    exact (div_lt_one hden).2 (by linarith)
  have hs := Real.sum_range_le_log_div hu0 hu1 1
  norm_num [Finset.sum_range_succ] at hs
  have hratio : (1 + u) / (1 - u) = 1 / w := by
    dsimp [u]
    have hune : 1 - (1 - w) / (1 + w) ≠ 0 := by
      have : 0 < 1 - (1 - w) / (1 + w) := by
        rw [sub_pos, div_lt_one hden]
        linarith
      exact this.ne'
    field_simp [hw.ne', hden.ne', hune] <;> ring
  rw [hratio] at hs
  simp only [one_div, Real.log_inv] at hs
  have hs2 : 2 * u ≤ -Real.log w := by linarith
  have hs3 : 2 * (1 - w) / (1 + w) ≤ -Real.log w := by
    convert hs2 using 1 <;> dsimp [u] <;> ring
  have hs4 := (div_le_iff₀ hden).1 hs3
  nlinarith

/-- Both exponential endpoints imply the estimate linearly interpolated in `w`. -/
lemma interpolated_exp_bound {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ Real.exp x + 1 + 8 * w + 8 * w * Real.exp (-x) -
      7 * (1 + w) * x / 2 := by
  let C := 8 * (1 + Real.exp (-x)) - (7 / 2 : ℝ) * x
  have hC0 : 0 ≤ Real.exp x + 1 - (7 / 2 : ℝ) * x := endpoint_zero_exp hx
  have hC1 : 0 ≤ Real.exp x + 9 + 8 * Real.exp (-x) - 7 * x :=
    endpoint_one_exp hx
  by_cases hC : 0 ≤ C
  · have hmul := mul_nonneg hw hC
    dsimp [C] at hmul
    nlinarith
  · have hC' : C ≤ 0 := le_of_not_ge hC
    have hmul := mul_nonneg (sub_nonneg.2 hw1) (neg_nonneg.2 hC')
    dsimp [C] at hmul
    nlinarith

/-- The normalized quotient estimate in the exponential coordinate `x = -t log w`. -/
lemma normalized_quotient_bound {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    0 ≤ (w ^ t)⁻¹ + 1 + 8 * w + 8 * w * w ^ t - 7 * (t * (1 - w)) := by
  let x := -t * Real.log w
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le hw1
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hlog)]
  have hpow : w ^ t = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hw]
    dsimp [x]
    congr 1
    ring
  have hinv : (w ^ t)⁻¹ = Real.exp x := by
    rw [hpow, Real.exp_neg]
    simp
  have hmean := two_mul_one_sub_le_one_add_mul_neg_log hw hw1
  have hmul := mul_le_mul_of_nonneg_left hmean ht.le
  have hyx : t * (1 - w) ≤ (1 + w) * x / 2 := by
    dsimp [x] at hmul ⊢
    nlinarith
  have hinterp := interpolated_exp_bound hx hw.le hw1
  rw [hinv, hpow]
  dsimp [x] at hinterp hyx ⊢
  nlinarith

/-- The sharp one-sided rational bound `pairU - 1 ≤ 1 / 7`. -/
lemma pairU_sub_one_le_seventh {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w - 1 ≤ (1 / 7 : ℝ) := by
  let A := w ^ t
  let y := t * (1 - w)
  have hA : 0 < A := Real.rpow_pos_of_pos hw t
  have hD : 0 < (1 + A) * (1 + w * A) := by positivity
  have hnorm := normalized_quotient_bound ht hw hw1
  have hmul := mul_nonneg hA.le hnorm
  have hAinv : A * (w ^ t)⁻¹ = 1 := by dsimp [A]; field_simp
  have hscaled : 0 ≤ 1 + A + 8 * w * A + 8 * w * A ^ 2 - 7 * A * y := by
    dsimp [A, y] at hAinv ⊢
    nlinarith
  rw [RationalCap.pairU_sub_one_eq_quotient hw]
  rw [div_le_iff₀ hD]
  dsimp [A, y] at hscaled ⊢
  nlinarith

/-- The sum of the two absolute scalar coefficients is at most `9 / 7`. -/
lemma abs_pairU_add_abs_one_sub_pairU_le_ninths {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    |pairU t w| + |1 - pairU t w| ≤ (9 / 7 : ℝ) := by
  have hlo := pairU_lower ht hw hw1
  have hhi := pairU_sub_one_le_seventh ht hw hw1
  rw [abs_of_nonneg (by linarith : 0 ≤ pairU t w)]
  by_cases h : 1 ≤ pairU t w
  · rw [abs_of_nonpos (by linarith : 1 - pairU t w ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - pairU t w)]
    linarith

/-- The `9 / 7` cap for ordered positive counts. -/
lemma twoCoeff_bound_ordered_ninths {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (9 / 7 : ℝ) := by
  have hgrad : twoCoeff s x y = pairU (s - 1) (x / y) := by
    rw [m10_twoCoeff_eq_gradFst]
    exact gradFst_eq_pairU (s := s - 1) (by linarith) hx hy hxy
  have hsum := m10_twoCoeff_add_swap (s := s) hx hy
  have hsecond : twoCoeff s y x = 1 - pairU (s - 1) (x / y) := by
    rw [hgrad] at hsum
    linarith
  rw [hgrad, hsecond]
  exact abs_pairU_add_abs_one_sub_pairU_le_ninths (t := s - 1) (w := x / y)
    (by linarith) (div_pos hx hy) ((div_le_one hy).2 hxy)

/-- The `9 / 7` cap for arbitrary positive counts when `s > 1`. -/
lemma twoCoeff_bound_ninths_of_one_lt {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (9 / 7 : ℝ) := by
  rcases le_total x y with hxy | hyx
  · exact twoCoeff_bound_ordered_ninths hs hx hy hxy
  · rw [add_comm]
    exact twoCoeff_bound_ordered_ninths hs hy hx hyx

/-- The `9 / 7` cap, including the endpoint `s = 1`. -/
lemma twoCoeff_bound_ninths {s x y : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (9 / 7 : ℝ) := by
  by_cases h : s = 1
  · subst s
    have hbound := m10_twoCoeff_bound_min (s := (1 : ℝ)) le_rfl hx hy
    have hbound' : |twoCoeff 1 x y| + |twoCoeff 1 y x| ≤ (1 : ℝ) := by
      simpa using hbound
    norm_num at hbound' ⊢
    linarith
  · exact twoCoeff_bound_ninths_of_one_lt (lt_of_le_of_ne hs (Ne.symm h)) hx hy

/-- The certified absolute-coefficient cap. -/
noncomputable def sharpCap : ℝ := 9 / 7

/-- The new cap is strictly smaller than `RationalCap.rationalCap = 39 / 25`. -/
lemma sharpCap_lt_rationalCap : sharpCap < RationalCap.rationalCap := by
  norm_num [sharpCap, RationalCap.rationalCap]

end SafeAgents.Rough.SharpCap

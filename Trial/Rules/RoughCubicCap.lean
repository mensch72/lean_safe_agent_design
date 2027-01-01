import Trial.Rules.RoughBoundaryLayer

/-!
# A cubic logarithmic-mean bound and the scalar cap `5 / 4`

The one-sided estimate is proved in the normalized exponential coordinate
`x = -t * log w`. A cubic upper bound for the logarithmic mean is obtained
from the third partial sum of the atanh series. After substitution, the
resulting cubic in `w` is written in its Bernstein basis. All four
coefficients follow from the quartic Taylor lower bound for `exp` and explicit
sum-of-squares certificates.
-/

namespace SafeAgents.Rough.CubicCap

open scoped Real
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge

/-- The cubic upper bound for `(1 - w) / (-log w)` used below. -/
noncomputable def cubicBound (w : ℝ) : ℝ :=
  1 / 3 + w - w ^ 2 / 2 + w ^ 3 / 6

lemma cubicBound_eq (w : ℝ) :
    cubicBound w = (1 + w) / 2 - (1 - w) ^ 3 / 6 := by
  dsimp [cubicBound]
  ring

lemma cubicBound_nonneg {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ cubicBound w := by
  have hw' : 0 ≤ 1 - w := by linarith
  rw [show cubicBound w =
    (1 / 3 : ℝ) * (1 - w) ^ 3 + 2 * w * (1 - w) ^ 2 +
      (5 / 2 : ℝ) * w ^ 2 * (1 - w) + w ^ 3 by
    dsimp [cubicBound]
    ring]
  positivity

/-- The cleared polynomial inequality behind the cubic logarithmic bound.
The right-hand side is a nonnegative Bernstein basis expansion on `[0, 1]`. -/
lemma log_algebra_poly {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ -24 * u ^ 8 + 18 * u ^ 7 - 4 * u ^ 6 + 48 * u ^ 5 -
      60 * u ^ 4 + 30 * u ^ 3 := by
  have hu1' : 0 ≤ 1 - u := by linarith
  rw [show -24 * u ^ 8 + 18 * u ^ 7 - 4 * u ^ 6 + 48 * u ^ 5 -
      60 * u ^ 4 + 30 * u ^ 3 =
    30 * u ^ 3 * (1 - u) ^ 5 + 90 * u ^ 4 * (1 - u) ^ 4 +
      108 * u ^ 5 * (1 - u) ^ 3 + 80 * u ^ 6 * (1 - u) ^ 2 +
      64 * u ^ 7 * (1 - u) + 8 * u ^ 8 by ring]
  positivity

/-- The third atanh partial sum already dominates the rational function
needed for the cubic bound. -/
lemma one_sub_le_cubicBound_mul_partial {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    let u := (1 - w) / (1 + w)
    1 - w ≤ cubicBound w * (2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5) := by
  dsimp only
  let u := (1 - w) / (1 + w)
  have hden : 0 < 1 + w := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact (div_le_one hden).2 (by linarith)
  have hwu : w = (1 - u) / (1 + u) := by
    dsimp [u]
    have huden : 1 + (1 - w) / (1 + w) ≠ 0 := by positivity
    field_simp [hden.ne', huden]
    ring
  have hpoly := log_algebra_poly hu hu1
  have hid : cubicBound w * (2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5) - (1 - w) =
      (-24 * u ^ 8 + 18 * u ^ 7 - 4 * u ^ 6 + 48 * u ^ 5 -
        60 * u ^ 4 + 30 * u ^ 3) / (45 * (1 + u) ^ 3) := by
    rw [hwu]
    dsimp [cubicBound]
    have huden : 1 + u ≠ 0 := by linarith
    field_simp [huden]
    ring
  have hfrac : 0 ≤ (-24 * u ^ 8 + 18 * u ^ 7 - 4 * u ^ 6 + 48 * u ^ 5 -
        60 * u ^ 4 + 30 * u ^ 3) / (45 * (1 + u) ^ 3) :=
    div_nonneg hpoly (by positivity)
  rw [← hid] at hfrac
  linarith

/-- A division-free cubic logarithmic-mean upper bound. -/
lemma one_sub_le_cubicBound_mul_neg_log {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    1 - w ≤ cubicBound w * (-Real.log w) := by
  by_cases h : w = 1
  · subst w
    norm_num [cubicBound]
  have hwlt : w < 1 := lt_of_le_of_ne hw1 h
  let u := (1 - w) / (1 + w)
  have hden : 0 < 1 + w := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]
    exact (div_lt_one hden).2 (by linarith)
  have hs := Real.sum_range_le_log_div hu hu1 3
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
  have hsum : 2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5 ≤ -Real.log w := by
    linarith
  have hpartial := one_sub_le_cubicBound_mul_partial hw hw1
  dsimp only at hpartial
  change 1 - w ≤ cubicBound w * (2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / 5) at hpartial
  have hq : 0 ≤ cubicBound w := cubicBound_nonneg hw.le hw1
  exact hpartial.trans (mul_le_mul_of_nonneg_left hsum hq)

lemma quartic_poly_zero (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 40 * x + 48 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 4), sq_nonneg (x - 3 / 4)]

lemma quartic_poly_one (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 104 * x + 120 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 8), sq_nonneg (x - 3 / 2)]

lemma quartic_poly_two (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 136 * x + 192 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 10), sq_nonneg (x - 12 / 7)]

lemma quartic_poly_three (x : ℝ) :
    0 ≤ x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 - 168 * x + 264 := by
  nlinarith [sq_nonneg (x ^ 2 + 2 * x - 12), sq_nonneg (x - 15 / 8)]

lemma bernstein_coeff_zero {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 1 - (8 / 3 : ℝ) * x := by
  have h := SharpCap.quartic_le_exp hx
  have hp := quartic_poly_zero x
  nlinarith

lemma bernstein_coeff_one {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 4 + 3 * Real.exp (-x) - (16 / 3 : ℝ) * x := by
  have h := SharpCap.quartic_le_exp hx
  have hp := quartic_poly_one x
  have he := Real.exp_pos (-x)
  nlinarith

lemma bernstein_coeff_two {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 7 + 6 * Real.exp (-x) - (20 / 3 : ℝ) * x := by
  have h := SharpCap.quartic_le_exp hx
  have hp := quartic_poly_two x
  have he := Real.exp_pos (-x)
  nlinarith

lemma bernstein_coeff_three {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x + 10 + 9 * Real.exp (-x) - 8 * x := by
  have h := SharpCap.quartic_le_exp hx
  have hp := quartic_poly_three x
  have he := Real.exp_pos (-x)
  nlinarith

/-- The normalized exponential estimate after the cubic logarithmic bound.
The proof is a Bernstein-basis decomposition in `w`. -/
lemma normalized_cubic_exp_bound {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ Real.exp x + 1 + 9 * w + 9 * w * Real.exp (-x) -
      8 * cubicBound w * x := by
  let b0 := Real.exp x + 1 - (8 / 3 : ℝ) * x
  let b1 := Real.exp x + 4 + 3 * Real.exp (-x) - (16 / 3 : ℝ) * x
  let b2 := Real.exp x + 7 + 6 * Real.exp (-x) - (20 / 3 : ℝ) * x
  let b3 := Real.exp x + 10 + 9 * Real.exp (-x) - 8 * x
  have hb0 : 0 ≤ b0 := bernstein_coeff_zero hx
  have hb1 : 0 ≤ b1 := bernstein_coeff_one hx
  have hb2 : 0 ≤ b2 := bernstein_coeff_two hx
  have hb3 : 0 ≤ b3 := bernstein_coeff_three hx
  have hw' : 0 ≤ 1 - w := by linarith
  have hid : Real.exp x + 1 + 9 * w + 9 * w * Real.exp (-x) -
      8 * cubicBound w * x =
      b0 * (1 - w) ^ 3 + 3 * b1 * w * (1 - w) ^ 2 +
        3 * b2 * w ^ 2 * (1 - w) + b3 * w ^ 3 := by
    dsimp [b0, b1, b2, b3, cubicBound]
    ring
  rw [hid]
  positivity

/-- The normalized quotient estimate in the coordinate `x = -t * log w`. -/
lemma normalized_quotient_bound_cubic {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    0 ≤ (w ^ t)⁻¹ + 1 + 9 * w + 9 * w * w ^ t - 8 * (t * (1 - w)) := by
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
  have hmean := one_sub_le_cubicBound_mul_neg_log hw hw1
  have hmul := mul_le_mul_of_nonneg_left hmean ht.le
  have hyx : t * (1 - w) ≤ cubicBound w * x := by
    dsimp [x]
    convert hmul using 1 <;> ring
  have hexp := normalized_cubic_exp_bound hx hw.le hw1
  rw [hinv, hpow]
  dsimp [x] at hexp hyx ⊢
  nlinarith

/-- The improved one-sided scalar bound `pairU - 1 ≤ 1 / 8`. -/
lemma pairU_sub_one_le_eighth {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w - 1 ≤ (1 / 8 : ℝ) := by
  let A := w ^ t
  let y := t * (1 - w)
  have hA : 0 < A := Real.rpow_pos_of_pos hw t
  have hD : 0 < (1 + A) * (1 + w * A) := by positivity
  have hnorm := normalized_quotient_bound_cubic ht hw hw1
  have hmul := mul_nonneg hA.le hnorm
  have hAinv : A * (w ^ t)⁻¹ = 1 := by dsimp [A]; field_simp
  have hscaled : 0 ≤ 1 + A + 9 * w * A + 9 * w * A ^ 2 - 8 * A * y := by
    dsimp [A, y] at hAinv ⊢
    nlinarith
  rw [RationalCap.pairU_sub_one_eq_quotient hw]
  rw [div_le_iff₀ hD]
  dsimp [A, y] at hscaled ⊢
  nlinarith

lemma pairU_le_nine_eighth {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w ≤ (9 / 8 : ℝ) := by
  linarith [pairU_sub_one_le_eighth ht hw hw1]

/-- The strict absolute-coefficient cap `5 / 4`. -/
lemma abs_pairU_add_abs_one_sub_pairU_le_five_fourths {t w : ℝ}
    (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    |pairU t w| + |1 - pairU t w| ≤ (5 / 4 : ℝ) := by
  have hlo := pairU_lower ht hw hw1
  have hhi := pairU_sub_one_le_eighth ht hw hw1
  rw [abs_of_nonneg (by linarith : 0 ≤ pairU t w)]
  by_cases h : 1 ≤ pairU t w
  · rw [abs_of_nonpos (by linarith : 1 - pairU t w ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - pairU t w)]
    linarith

lemma pairValue_le_five_fourths {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w ≤ (5 / 4 : ℝ) := by
  exact abs_pairU_add_abs_one_sub_pairU_le_five_fourths ht hw hw1

/-- The certified cap, strictly below the previous `9 / 7` cap. -/
noncomputable def cubicCap : ℝ := 5 / 4

lemma cubicCap_lt_sharpCap : cubicCap < SharpCap.sharpCap := by
  norm_num [cubicCap, SharpCap.sharpCap]

end SafeAgents.Rough.CubicCap

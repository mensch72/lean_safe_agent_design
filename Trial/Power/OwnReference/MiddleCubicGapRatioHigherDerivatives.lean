import Trial.Power.OwnReference.MiddleCubicGapRatioDerivatives

/-!
# Higher derivatives and refined convexity of the normalized middle-cubic critical gap

For the normalized critical-point gap
`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)` of a monic cubic with adjacent
root-gap ratio `r`, this file proves the explicit third derivative

`g'''(r) = (8 r^5 - 4 r^4 - 31 r^3 - 59 r^2 - 41 r - 17) /
  (4 (1 + r)^4 (r^2 + r + 1)^2 sqrt (r^2 + r + 1))`.

The degree-five numerator has rational sign certificates: it is negative on
`[0, 29/10]` and positive on `[3, ∞)`.  Consequently `g''` is strictly
decreasing on `[0, 29/10]` and strictly increasing on `[3, ∞)`, while `g'''`
is negative on `[0, 29/10]` and positive on `[3, ∞)`.

The cubic numerator of `g''` is in addition positive on `[0, 49/25]` and
negative on `[197/100, ∞)`, refining the merged convexity interval `[0, 3/2]`
to `[0, 49/25]` and the merged concavity interval `[2, ∞)` to
`[197/100, ∞)`.  Exact rational third-derivative values are recorded at
`3/5`, `5/3`, `7/8`, `8/7` and `1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives

/-- The explicit third derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapThirdDeriv (r : ℝ) : ℝ :=
  (8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17) /
    (4 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 2 * Real.sqrt (r ^ 2 + r + 1))

private lemma higher_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_higher_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_higher_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_higher_gapRadicand r).sqrt (higher_gapRadicand_pos r).ne'

private lemma higher_secondNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ => -4 * x ^ 3 + 3 * x ^ 2 + 6 * x + 7)
      (-12 * r ^ 2 + 6 * r + 6) r := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have h := (((h3.const_mul (-4)).add (h2.const_mul 3)).add (h1.const_mul 6)).add_const 7
  convert h using 1
  ring

private lemma higher_secondDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 6 * (1 + x) ^ 3 * (x ^ 2 + x + 1) * Real.sqrt (x ^ 2 + x + 1))
      (6 * ((3 * (1 + r) ^ 2 * (r ^ 2 + r + 1) +
          (1 + r) ^ 3 * (2 * r + 1)) * Real.sqrt (r ^ 2 + r + 1) +
        (1 + r) ^ 3 * (r ^ 2 + r + 1) *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hcube : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + r) ^ 2) r := by
    convert hone.pow 3 using 1
    norm_num
  have hQ := hasDerivAt_higher_gapRadicand r
  have hprod : HasDerivAt (fun x : ℝ => (1 + x) ^ 3 * (x ^ 2 + x + 1))
      (3 * (1 + r) ^ 2 * (r ^ 2 + r + 1) + (1 + r) ^ 3 * (2 * r + 1)) r :=
    hcube.mul hQ
  have hsqrt := hasDerivAt_higher_gapSqrt r
  have h := (hprod.const_mul 6).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit second-derivative function has the stated third derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapSecondDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapSecondDeriv
      (middleCubicNormalizedGapThirdDeriv r) r := by
  have hN := higher_secondNumerator_hasDerivAt r
  have hD := higher_secondDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (higher_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      6 * (1 + r) ^ 3 * (r ^ 2 + r + 1) * Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapSecondDeriv middleCubicNormalizedGapThirdDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (higher_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit second-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapSecondDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapSecondDeriv r =
      middleCubicNormalizedGapThirdDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapSecondDeriv hr).deriv

/-- The genuine third derivative of the normalized gap has the explicit closed
form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv middleCubicNormalizedGapOfRatio))
      (middleCubicNormalizedGapThirdDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapSecondDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The third derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv middleCubicNormalizedGapOfRatio)) r =
      middleCubicNormalizedGapThirdDeriv r :=
  (hasDerivAt_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private lemma higher_secondNumerator_pos_of_le_49_25 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 49 / 25) :
    0 < -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 := by
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      (1 / 16807 : ℝ) *
        (15625 * (49 / 25 - r) ^ 3 + 73125 * r * (49 / 25 - r) ^ 2 +
          125100 * r ^ 2 * (49 / 25 - r) + 372 * r ^ 3) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (49 / 25 : ℝ) - r := by linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst r
    positivity
  · positivity

private lemma higher_secondNumerator_neg_of_ge_197_100 {r : ℝ}
    (hr : 197 / 100 ≤ r) :
    -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 < 0 := by
  let s : ℝ := r - 197 / 100
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      -(14849 / 125000 + 71877 / 2500 * s + 516 / 25 * s ^ 2 + 4 * s ^ 3) := by
    dsimp [s]
    ring
  rw [hrep]
  have hpos : 0 < 14849 / 125000 + 71877 / 2500 * s + 516 / 25 * s ^ 2 + 4 * s ^ 3 := by
    positivity
  linarith

private lemma higher_thirdNumerator_neg_of_le_29_10 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 29 / 10) :
    8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 < 0 := by
  have hrep : 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 =
      -((1 / 20511149 : ℝ) *
        (1700000 * (29 / 10 - r) ^ 5 + 20390000 * r * (29 / 10 - r) ^ 4 +
          114179000 * r ^ 2 * (29 / 10 - r) ^ 3 +
          312802900 * r ^ 3 * (29 / 10 - r) ^ 2 +
          384420040 * r ^ 4 * (29 / 10 - r) + 3016948 * r ^ 5)) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (29 / 10 : ℝ) - r := by linarith
  have hpos : 0 < (1 / 20511149 : ℝ) *
      (1700000 * (29 / 10 - r) ^ 5 + 20390000 * r * (29 / 10 - r) ^ 4 +
        114179000 * r ^ 2 * (29 / 10 - r) ^ 3 +
        312802900 * r ^ 3 * (29 / 10 - r) ^ 2 +
        384420040 * r ^ 4 * (29 / 10 - r) + 3016948 * r ^ 5) := by
    rcases eq_or_lt_of_le hr with h0 | hpos
    · subst r
      positivity
    · positivity
  linarith

private lemma higher_thirdNumerator_pos_of_ge_three {r : ℝ} (hr : 3 ≤ r) :
    0 < 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 := by
  let s : ℝ := r - 3
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 =
      112 + 1576 * s + 1606 * s ^ 2 + 641 * s ^ 3 + 116 * s ^ 4 + 8 * s ^ 5 := by
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma higher_secondDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 6 * (1 + r) ^ 3 * (r ^ 2 + r + 1) * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := higher_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

private lemma higher_thirdDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 4 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 2 * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := higher_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

/-- A refined rational second-order sign certificate: the second derivative is
strictly positive throughout `(0, 49/25]`. -/
theorem middleCubicNormalizedGapSecondDeriv_pos_of_le_49_25 {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 49 / 25) :
    0 < middleCubicNormalizedGapSecondDeriv r := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_pos (higher_secondNumerator_pos_of_le_49_25 hr.le hrle)
    (higher_secondDenominator_pos hr)

/-- A refined rational second-order sign certificate: the second derivative is
strictly negative throughout `[197/100, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_neg_of_ge_197_100 {r : ℝ}
    (hr : 197 / 100 ≤ r) :
    middleCubicNormalizedGapSecondDeriv r < 0 := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_neg_of_neg_of_pos (higher_secondNumerator_neg_of_ge_197_100 hr)
    (higher_secondDenominator_pos (by linarith))

/-- A rational third-order sign certificate: the third derivative is strictly
negative throughout `(0, 29/10]`. -/
theorem middleCubicNormalizedGapThirdDeriv_neg_of_le_29_10 {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 29 / 10) :
    middleCubicNormalizedGapThirdDeriv r < 0 := by
  unfold middleCubicNormalizedGapThirdDeriv
  exact div_neg_of_neg_of_pos (higher_thirdNumerator_neg_of_le_29_10 hr.le hrle)
    (higher_thirdDenominator_pos hr)

/-- A rational third-order sign certificate: the third derivative is strictly
positive throughout `[3, ∞)`. -/
theorem middleCubicNormalizedGapThirdDeriv_pos_of_ge_three {r : ℝ} (hr : 3 ≤ r) :
    0 < middleCubicNormalizedGapThirdDeriv r := by
  unfold middleCubicNormalizedGapThirdDeriv
  exact div_pos (higher_thirdNumerator_pos_of_ge_three hr)
    (higher_thirdDenominator_pos (by linarith))

/-- The normalized middle-cubic critical gap is convex on the refined rational
interval `[0, 49/25]`. -/
theorem middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_49_25 :
    ConvexOn ℝ (Icc 0 (49 / 25)) middleCubicNormalizedGapOfRatio := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapDeriv)
    (f'' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSecondDeriv_pos_of_le_49_25 hx.1 hx.2.le).le

/-- The normalized middle-cubic critical gap is concave on the refined rational
interval `[197/100, ∞)`. -/
theorem middleCubicNormalizedGapOfRatio_concaveOn_Ici_197_100 :
    ConcaveOn ℝ (Ici (197 / 100)) middleCubicNormalizedGapOfRatio := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapDeriv)
    (f'' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 197 / 100 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 197 / 100 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 197 / 100 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 197 / 100 < x at hx
    exact (middleCubicNormalizedGapSecondDeriv_neg_of_ge_197_100 hx.le).le

/-- The first derivative of the normalized gap is strictly increasing on the
refined rational interval `[0, 49/25]`. -/
theorem middleCubicNormalizedGapDeriv_strictMonoOn_Icc_zero_49_25 :
    StrictMonoOn middleCubicNormalizedGapDeriv (Icc 0 (49 / 25)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSecondDeriv_pos_of_le_49_25 hx.1 hx.2.le

/-- The first derivative of the normalized gap is strictly decreasing on the
refined rational interval `[197/100, ∞)`. -/
theorem middleCubicNormalizedGapDeriv_strictAntiOn_Ici_197_100 :
    StrictAntiOn middleCubicNormalizedGapDeriv (Ici (197 / 100)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_
  · intro x hx
    change 197 / 100 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 197 / 100 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 197 / 100 < x at hx
    exact middleCubicNormalizedGapSecondDeriv_neg_of_ge_197_100 hx.le

/-- The second derivative of the normalized gap is strictly decreasing on the
rational interval `[0, 29/10]`. -/
theorem middleCubicNormalizedGapSecondDeriv_strictAntiOn_Icc_zero_29_10 :
    StrictAntiOn middleCubicNormalizedGapSecondDeriv (Icc 0 (29 / 10)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirdDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapThirdDeriv_neg_of_le_29_10 hx.1 hx.2.le

/-- The second derivative of the normalized gap is strictly increasing on the
rational interval `[3, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_strictMonoOn_Ici_three :
    StrictMonoOn middleCubicNormalizedGapSecondDeriv (Ici 3) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirdDeriv) ?_ ?_ ?_
  · intro x hx
    change 3 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 3 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 3 < x at hx
    exact middleCubicNormalizedGapThirdDeriv_pos_of_ge_three hx.le

private lemma higher_gapSqrt_three_fifths :
    Real.sqrt ((3 / 5 : ℝ) ^ 2 + 3 / 5 + 1) = 7 / 5 := by
  rw [show (3 / 5 : ℝ) ^ 2 + 3 / 5 + 1 = (7 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma higher_gapSqrt_five_thirds :
    Real.sqrt ((5 / 3 : ℝ) ^ 2 + 5 / 3 + 1) = 7 / 3 := by
  rw [show (5 / 3 : ℝ) ^ 2 + 5 / 3 + 1 = (7 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma higher_gapSqrt_seven_eighths :
    Real.sqrt ((7 / 8 : ℝ) ^ 2 + 7 / 8 + 1) = 13 / 8 := by
  rw [show (7 / 8 : ℝ) ^ 2 + 7 / 8 + 1 = (13 / 8) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma higher_gapSqrt_eight_sevenths :
    Real.sqrt ((8 / 7 : ℝ) ^ 2 + 8 / 7 + 1) = 13 / 7 := by
  rw [show (8 / 7 : ℝ) ^ 2 + 8 / 7 + 1 = (13 / 7) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact third derivative at the fresh rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapThirdDeriv_three_fifths :
    middleCubicNormalizedGapThirdDeriv (3 / 5) = -8475625 / 17210368 := by
  unfold middleCubicNormalizedGapThirdDeriv
  rw [higher_gapSqrt_three_fifths]
  norm_num

/-- Exact third derivative at the fresh rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapThirdDeriv_five_thirds :
    middleCubicNormalizedGapThirdDeriv (5 / 3) = -394551 / 17210368 := by
  unfold middleCubicNormalizedGapThirdDeriv
  rw [higher_gapSqrt_five_thirds]
  norm_num

/-- Exact third derivative at the fresh rational root ratio `7/8`. -/
theorem middleCubicNormalizedGapThirdDeriv_seven_eighths :
    middleCubicNormalizedGapThirdDeriv (7 / 8) = -3927744512 / 18796708125 := by
  unfold middleCubicNormalizedGapThirdDeriv
  rw [higher_gapSqrt_seven_eighths]
  norm_num

/-- Exact third derivative at the fresh rational root ratio `8/7`. -/
theorem middleCubicNormalizedGapThirdDeriv_eight_sevenths :
    middleCubicNormalizedGapThirdDeriv (8 / 7) = -7199847487 / 75186832500 := by
  unfold middleCubicNormalizedGapThirdDeriv
  rw [higher_gapSqrt_eight_sevenths]
  norm_num

/-- Exact third derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapThirdDeriv_one :
    middleCubicNormalizedGapThirdDeriv 1 = -Real.sqrt 3 / 12 := by
  unfold middleCubicNormalizedGapThirdDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives

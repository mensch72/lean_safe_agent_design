import Trial.Power.OwnReference.MiddleCubicGapRatioMonotonicity

/-!
# Derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap `g(r)` of a monic cubic with adjacent
root-gap ratio `r`, this file proves the explicit first- and second-derivative
formulas

`g'(r) = (r - 1) / (3 * (1 + r)^2 * sqrt (r^2 + r + 1))` and
`g''(r) = (-4*r^3 + 3*r^2 + 6*r + 7) /
  (6 * (1 + r)^3 * (r^2 + r + 1) * sqrt (r^2 + r + 1))`.

The cubic numerator in `g''` has rational sign certificates.  In particular,
`g` is convex on `[0, 3/2]` and concave on `[2, ∞)`, with exact rational
derivative values at `r = 3/5` and `r = 5/3`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity

/-- The explicit first derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapDeriv (r : ℝ) : ℝ :=
  (r - 1) / (3 * (1 + r) ^ 2 * Real.sqrt (r ^ 2 + r + 1))

/-- The explicit second derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapSecondDeriv (r : ℝ) : ℝ :=
  (-4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7) /
    (6 * (1 + r) ^ 3 * (r ^ 2 + r + 1) * Real.sqrt (r ^ 2 + r + 1))

private lemma middleCubic_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_middleCubic_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_middleCubic_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_middleCubic_gapRadicand r).sqrt (middleCubic_gapRadicand_pos r).ne'

/-- The normalized middle-cubic critical gap has the stated explicit first
derivative at every nonnegative root gap ratio. -/
lemma hasDerivAt_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapOfRatio
      (middleCubicNormalizedGapDeriv r) r := by
  have hs := (hasDerivAt_middleCubic_gapSqrt r).const_mul (2 / 3 : ℝ)
  have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hden : (1 : ℝ) + r ≠ 0 := by linarith
  have h := hs.div hd hden
  unfold middleCubicNormalizedGapOfRatio middleCubicNormalizedGapDeriv
  convert h using 1
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (middleCubic_gapRadicand_pos r)).ne'
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (middleCubic_gapRadicand_pos r).le
  field_simp [hs0, hden]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The derivative of the normalized middle-cubic critical gap equals the
explicit rational-square-root expression. -/
theorem deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapOfRatio r = middleCubicNormalizedGapDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapOfRatio hr).deriv

/-- The explicit first-derivative function has the stated second derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapDeriv
      (middleCubicNormalizedGapSecondDeriv r) r := by
  have hn : HasDerivAt (fun x : ℝ => x - 1) 1 r := by
    simpa using (hasDerivAt_id r).sub_const 1
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have honepow : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + r)) r := by
    convert hone.pow 2 using 1
    norm_num
  have hs := hasDerivAt_middleCubic_gapSqrt r
  have hden := (honepow.const_mul (3 : ℝ)).mul hs
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (middleCubic_gapRadicand_pos r)).ne'
  have hone0 : (1 : ℝ) + r ≠ 0 := by linarith
  have hden0 : 3 * (1 + r) ^ 2 * Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have h := hn.div hden hden0
  dsimp at h
  unfold middleCubicNormalizedGapDeriv middleCubicNormalizedGapSecondDeriv
  convert h using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (middleCubic_gapRadicand_pos r).le
  field_simp [hs0, hone0]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit first-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapDeriv r = middleCubicNormalizedGapSecondDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapDeriv hr).deriv

/-- On the positive root-ratio axis, the derivative of `deriv g` is the
explicit second-derivative function. -/
lemma hasDerivAt_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv middleCubicNormalizedGapOfRatio)
      (middleCubicNormalizedGapSecondDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_middleCubicNormalizedGapOfRatio hx.le

/-- The genuine second derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
theorem deriv_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv middleCubicNormalizedGapOfRatio) r =
      middleCubicNormalizedGapSecondDeriv r :=
  (hasDerivAt_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private lemma middleCubic_secondNumerator_pos_of_le_three_halves {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 3 / 2) :
    0 < -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 := by
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      (8 / 27 : ℝ) * (7 * (3 / 2 - r) ^ 3 + 30 * r * (3 / 2 - r) ^ 2 +
        (183 / 4 : ℝ) * r ^ 2 * (3 / 2 - r) + (37 / 4 : ℝ) * r ^ 3) := by
    ring
  rw [hrep]
  have hrem : 0 ≤ (3 / 2 : ℝ) - r := by linarith
  positivity

private lemma middleCubic_secondNumerator_neg_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 < 0 := by
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      -1 - 30 * (r - 2) - 21 * (r - 2) ^ 2 - 4 * (r - 2) ^ 3 := by
    ring
  rw [hrep]
  have hnonneg : 0 ≤ r - 2 := by linarith
  have hsum : 0 ≤ 30 * (r - 2) + 21 * (r - 2) ^ 2 + 4 * (r - 2) ^ 3 := by
    positivity
  nlinarith

private lemma middleCubic_secondDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 6 * (1 + r) ^ 3 * (r ^ 2 + r + 1) * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := middleCubic_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

/-- A rational second-order sign certificate: the second derivative is
strictly positive throughout `(0, 3/2]`. -/
theorem middleCubicNormalizedGapSecondDeriv_pos_of_le_three_halves {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 3 / 2) :
    0 < middleCubicNormalizedGapSecondDeriv r := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_pos (middleCubic_secondNumerator_pos_of_le_three_halves hr hrle)
    (middleCubic_secondDenominator_pos hr)

/-- A rational second-order sign certificate: the second derivative is
strictly negative throughout `[2, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_neg_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    middleCubicNormalizedGapSecondDeriv r < 0 := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_neg_of_neg_of_pos (middleCubic_secondNumerator_neg_of_two_le hr)
    (middleCubic_secondDenominator_pos (by linarith))

/-- The normalized middle-cubic critical gap is convex on the explicit
rational interval `[0, 3/2]`. -/
theorem middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_three_halves :
    ConvexOn ℝ (Icc 0 (3 / 2)) middleCubicNormalizedGapOfRatio := by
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
    exact (middleCubicNormalizedGapSecondDeriv_pos_of_le_three_halves hx.1 hx.2.le).le

/-- The normalized middle-cubic critical gap is concave on `[2, ∞)`. -/
theorem middleCubicNormalizedGapOfRatio_concaveOn_Ici_two :
    ConcaveOn ℝ (Ici 2) middleCubicNormalizedGapOfRatio := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapDeriv)
    (f'' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 2 ≤ x at hx
    have hx0 : 0 ≤ x := by linarith
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (middleCubicNormalizedGapSecondDeriv_neg_of_two_le hx.le).le

private lemma middleCubic_gapSqrt_three_fifths :
    Real.sqrt ((3 / 5 : ℝ) ^ 2 + 3 / 5 + 1) = 7 / 5 := by
  rw [show (3 / 5 : ℝ) ^ 2 + 3 / 5 + 1 = (7 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma middleCubic_gapSqrt_five_thirds :
    Real.sqrt ((5 / 3 : ℝ) ^ 2 + 5 / 3 + 1) = 7 / 3 := by
  rw [show (5 / 3 : ℝ) ^ 2 + 5 / 3 + 1 = (7 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact first derivative at the fresh rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapDeriv_three_fifths :
    middleCubicNormalizedGapDeriv (3 / 5) = -25 / 672 := by
  unfold middleCubicNormalizedGapDeriv
  rw [middleCubic_gapSqrt_three_fifths]
  norm_num

/-- Exact second derivative at the fresh rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapSecondDeriv_three_fifths :
    middleCubicNormalizedGapSecondDeriv (3 / 5) = 21125 / 131712 := by
  unfold middleCubicNormalizedGapSecondDeriv
  rw [middleCubic_gapSqrt_three_fifths]
  norm_num

/-- Exact first derivative at the fresh rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapDeriv_five_thirds :
    middleCubicNormalizedGapDeriv (5 / 3) = 3 / 224 := by
  unfold middleCubicNormalizedGapDeriv
  rw [middleCubic_gapSqrt_five_thirds]
  norm_num

/-- Exact second derivative at the fresh rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapSecondDeriv_five_thirds :
    middleCubicNormalizedGapSecondDeriv (5 / 3) = 207 / 43904 := by
  unfold middleCubicNormalizedGapSecondDeriv
  rw [middleCubic_gapSqrt_five_thirds]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives

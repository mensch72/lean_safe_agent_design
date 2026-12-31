import Trial.Power.OwnReference.MiddleCubicGapRatioHigherDerivatives

/-!
# Fourth-order derivative statics and refined rational convexity intervals
for the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
fourth derivative

`g''''(r) = (-64 r^7 + 16 r^6 + 456 r^5 + 1235 r^4 + 1540 r^3
  + 1194 r^2 + 524 r + 139) / (8 (1 + r)^5 (r^2 + r + 1)^3 sqrt (r^2 + r + 1))`.

The degree-seven numerator has rational sign certificates: it is positive on
`[0, 31/8]` and negative on `[4, ∞)`. Consequently `g'''` is strictly
increasing on `[0, 31/8]` and strictly decreasing on `[4, ∞)`, while `g''` is
convex on `[0, 31/8]` and concave on `[4, ∞)`.

In addition the second- and third-derivative sign brackets are refined to
rational intervals: `g'' > 0` on `(0, 393/200]` and `g'' < 0` on
`[983/500, ∞)`, while `g''' < 0` on `(0, 2923/1000]` and `g''' > 0` on
`[731/250, ∞)`. Exact rational fourth-derivative values are recorded at
`3/5`, `5/3`, `7/8`, `8/7`, the fresh ratios `5/16` and `11/24`, and at
`1` and `4`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives

/-- The explicit fourth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapFourthDeriv (r : ℝ) : ℝ :=
  (-64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
      1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139) /
    (8 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 * Real.sqrt (r ^ 2 + r + 1))

private lemma fourth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_fourth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_fourth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_fourth_gapRadicand r).sqrt (fourth_gapRadicand_pos r).ne'

private lemma fourth_thirdNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 8 * x ^ 5 - 4 * x ^ 4 - 31 * x ^ 3 - 59 * x ^ 2 - 41 * x - 17)
      (40 * r ^ 4 - 16 * r ^ 3 - 93 * r ^ 2 - 118 * r - 41) r := by
  have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * r ^ 4) r := by
    simpa using hasDerivAt_pow 5 r
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have h := (((((h5.const_mul 8).sub (h4.const_mul 4)).sub (h3.const_mul 31)).sub
      (h2.const_mul 59)).sub (h1.const_mul 41)).sub_const 17
  convert h using 1
  ring

private lemma fourth_thirdDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 4 * (1 + x) ^ 4 * (x ^ 2 + x + 1) ^ 2 *
        Real.sqrt (x ^ 2 + x + 1))
      (4 * ((4 * (1 + r) ^ 3 * (r ^ 2 + r + 1) ^ 2 +
          (1 + r) ^ 4 * (2 * (r ^ 2 + r + 1) * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1) +
        (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 2 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow4 : HasDerivAt (fun x : ℝ => (1 + x) ^ 4) (4 * (1 + r) ^ 3) r := by
    convert hone.pow 4 using 1
    norm_num
  have hQ := hasDerivAt_fourth_gapRadicand r
  have hQ2 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 2)
      (2 * (r ^ 2 + r + 1) * (2 * r + 1)) r := by
    convert hQ.pow 2 using 1
    ring
  have hsqrt := hasDerivAt_fourth_gapSqrt r
  have hprod4 : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 4 * (x ^ 2 + x + 1) ^ 2)
      (4 * (1 + r) ^ 3 * (r ^ 2 + r + 1) ^ 2 +
        (1 + r) ^ 4 * (2 * (r ^ 2 + r + 1) * (2 * r + 1))) r :=
    hpow4.mul hQ2
  have h := (hprod4.const_mul 4).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit third-derivative function has the stated fourth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapThirdDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapThirdDeriv
      (middleCubicNormalizedGapFourthDeriv r) r := by
  have hN := fourth_thirdNumerator_hasDerivAt r
  have hD := fourth_thirdDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (fourth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      4 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 2 * Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapThirdDeriv middleCubicNormalizedGapFourthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (fourth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit third-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapThirdDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapThirdDeriv r =
      middleCubicNormalizedGapFourthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapThirdDeriv hr).deriv

/-- The genuine fourth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))
      (middleCubicNormalizedGapFourthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapThirdDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The fourth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))) r =
      middleCubicNormalizedGapFourthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private lemma fourth_fourthNumerator_pos_of_le_31_8 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 31 / 8) :
    0 < -64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
      1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139 := by
  have hrep : -64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
      1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139 =
      (1 / 27512614111 : ℝ) *
        (291504128 * (31 / 8 - r) ^ 7 + 6298796032 * r * (31 / 8 - r) ^ 6 +
          69270306816 * r ^ 2 * (31 / 8 - r) ^ 5 +
          449989099520 * r ^ 3 * (31 / 8 - r) ^ 4 +
          1806987404800 * r ^ 4 * (31 / 8 - r) ^ 3 +
          4160883474432 * r ^ 5 * (31 / 8 - r) ^ 2 +
          4503762316928 * r ^ 6 * (31 / 8 - r) + 2332859584 * r ^ 7) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (31 / 8 : ℝ) - r := by linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst r
    norm_num
  · positivity

private lemma fourth_fourthNumerator_neg_of_ge_four {r : ℝ} (hr : 4 ≤ r) :
    -64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
      1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139 < 0 := by
  let s : ℝ := r - 4
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : -64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
      1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139 =
      -(80037 + 752868 * s + 884742 * s ^ 2 + 458700 * s ^ 3 +
        129165 * s ^ 4 + 20664 * s ^ 5 + 1776 * s ^ 6 + 64 * s ^ 7) := by
    dsimp [s]
    ring
  rw [hrep]
  have hpos : 0 < 80037 + 752868 * s + 884742 * s ^ 2 + 458700 * s ^ 3 +
      129165 * s ^ 4 + 20664 * s ^ 5 + 1776 * s ^ 6 + 64 * s ^ 7 := by
    positivity
  linarith

private lemma fourth_fourthDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 8 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fourth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

/-- A rational fourth-order sign certificate: the fourth derivative is
strictly positive throughout `[0, 31/8]`. -/
theorem middleCubicNormalizedGapFourthDeriv_pos_of_le_31_8 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 31 / 8) :
    0 < middleCubicNormalizedGapFourthDeriv r := by
  unfold middleCubicNormalizedGapFourthDeriv
  exact div_pos (fourth_fourthNumerator_pos_of_le_31_8 hr hrle)
    (fourth_fourthDenominator_pos hr)

/-- A rational fourth-order sign certificate: the fourth derivative is
strictly negative throughout `[4, ∞)`. -/
theorem middleCubicNormalizedGapFourthDeriv_neg_of_ge_four {r : ℝ} (hr : 4 ≤ r) :
    middleCubicNormalizedGapFourthDeriv r < 0 := by
  unfold middleCubicNormalizedGapFourthDeriv
  exact div_neg_of_neg_of_pos (fourth_fourthNumerator_neg_of_ge_four hr)
    (fourth_fourthDenominator_pos (by linarith))

private lemma fourth_secondNumerator_pos_of_le_393_200 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 393 / 200) :
    0 < -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 := by
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      (1 / 60698457 : ℝ) *
        (56000000 * (393 / 200 - r) ^ 3 + 262320000 * r * (393 / 200 - r) ^ 2 +
          449309400 * r ^ 2 * (393 / 200 - r) + 195572 * r ^ 3) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (393 / 200 : ℝ) - r := by linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst r
    norm_num
  · positivity

private lemma fourth_secondNumerator_neg_of_ge_983_500 {r : ℝ}
    (hr : 983 / 500 ≤ r) :
    -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 < 0 := by
  let s : ℝ := r - 983 / 500
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : -4 * r ^ 3 + 3 * r ^ 2 + 6 * r + 7 =
      -(16089 / 3906250 + 1786617 / 62500 * s + 2574 / 125 * s ^ 2 + 4 * s ^ 3) := by
    dsimp [s]
    ring
  rw [hrep]
  have hpos : 0 < 16089 / 3906250 + 1786617 / 62500 * s + 2574 / 125 * s ^ 2 +
      4 * s ^ 3 := by
    positivity
  linarith

private lemma fourth_secondDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 6 * (1 + r) ^ 3 * (r ^ 2 + r + 1) * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fourth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

/-- A refined rational second-order sign certificate: the second derivative
is strictly positive throughout `(0, 393/200]`. -/
theorem middleCubicNormalizedGapSecondDeriv_pos_of_le_393_200 {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 393 / 200) :
    0 < middleCubicNormalizedGapSecondDeriv r := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_pos (fourth_secondNumerator_pos_of_le_393_200 hr.le hrle)
    (fourth_secondDenominator_pos hr)

/-- A refined rational second-order sign certificate: the second derivative
is strictly negative throughout `[983/500, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_neg_of_ge_983_500 {r : ℝ}
    (hr : 983 / 500 ≤ r) :
    middleCubicNormalizedGapSecondDeriv r < 0 := by
  unfold middleCubicNormalizedGapSecondDeriv
  exact div_neg_of_neg_of_pos (fourth_secondNumerator_neg_of_ge_983_500 hr)
    (fourth_secondDenominator_pos (by linarith))

private lemma fourth_thirdNumerator_neg_of_le_2923_1000 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 2923 / 1000) :
    8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 < 0 := by
  have hrep : 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 =
      -((1 / 213375266618830843 : ℝ) *
        (17000000000000000 * (2923 / 1000 - r) ^ 5 +
          204843000000000000 * r * (2923 / 1000 - r) ^ 4 +
          1153463811000000000 * r ^ 2 * (2923 / 1000 - r) ^ 3 +
          3175524471477000000 * r ^ 3 * (2923 / 1000 - r) ^ 2 +
          3917024400982164000 * r ^ 4 * (2923 / 1000 - r) +
          118607554517256 * r ^ 5)) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (2923 / 1000 : ℝ) - r := by linarith
  have hpos : 0 < (1 / 213375266618830843 : ℝ) *
      (17000000000000000 * (2923 / 1000 - r) ^ 5 +
        204843000000000000 * r * (2923 / 1000 - r) ^ 4 +
        1153463811000000000 * r ^ 2 * (2923 / 1000 - r) ^ 3 +
        3175524471477000000 * r ^ 3 * (2923 / 1000 - r) ^ 2 +
        3917024400982164000 * r ^ 4 * (2923 / 1000 - r) +
        118607554517256 * r ^ 5) := by
    rcases eq_or_lt_of_le hr with h0 | hpos
    · subst r
      norm_num
    · positivity
  linarith

private lemma fourth_thirdNumerator_pos_of_ge_731_250 {r : ℝ}
    (hr : 731 / 250 ≤ r) :
    0 < 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 := by
  let s : ℝ := r - 731 / 250
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : 8 * r ^ 5 - 4 * r ^ 4 - 31 * r ^ 3 - 59 * r ^ 2 - 41 * r - 17 =
      298516140677 / 244140625000 + 262264237817 / 195312500 * s +
        1143622639 / 781250 * s ^ 2 + 1894369 / 3125 * s ^ 3 +
        2824 / 25 * s ^ 4 + 8 * s ^ 5 := by
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma fourth_thirdDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 4 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 2 * Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fourth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

/-- A refined rational third-order sign certificate: the third derivative
is strictly negative throughout `(0, 2923/1000]`. -/
theorem middleCubicNormalizedGapThirdDeriv_neg_of_le_2923_1000 {r : ℝ}
    (hr : 0 < r) (hrle : r ≤ 2923 / 1000) :
    middleCubicNormalizedGapThirdDeriv r < 0 := by
  unfold middleCubicNormalizedGapThirdDeriv
  exact div_neg_of_neg_of_pos (fourth_thirdNumerator_neg_of_le_2923_1000 hr.le hrle)
    (fourth_thirdDenominator_pos hr)

/-- A refined rational third-order sign certificate: the third derivative
is strictly positive throughout `[731/250, ∞)`. -/
theorem middleCubicNormalizedGapThirdDeriv_pos_of_ge_731_250 {r : ℝ}
    (hr : 731 / 250 ≤ r) :
    0 < middleCubicNormalizedGapThirdDeriv r := by
  unfold middleCubicNormalizedGapThirdDeriv
  exact div_pos (fourth_thirdNumerator_pos_of_ge_731_250 hr)
    (fourth_thirdDenominator_pos (by linarith))

/-- The normalized middle-cubic critical gap is convex on the refined
rational interval `[0, 393/200]`. -/
theorem middleCubicNormalizedGapOfRatio_convexOn_Icc_zero_393_200 :
    ConvexOn ℝ (Icc 0 (393 / 200)) middleCubicNormalizedGapOfRatio := by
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
    exact (middleCubicNormalizedGapSecondDeriv_pos_of_le_393_200 hx.1 hx.2.le).le

/-- The normalized middle-cubic critical gap is concave on the refined
rational interval `[983/500, ∞)`. -/
theorem middleCubicNormalizedGapOfRatio_concaveOn_Ici_983_500 :
    ConcaveOn ℝ (Ici (983 / 500)) middleCubicNormalizedGapOfRatio := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapDeriv)
    (f'' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 983 / 500 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 983 / 500 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapOfRatio (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 983 / 500 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 983 / 500 < x at hx
    exact (middleCubicNormalizedGapSecondDeriv_neg_of_ge_983_500 hx.le).le

/-- The first derivative of the normalized gap is strictly increasing on the
refined rational interval `[0, 393/200]`. -/
theorem middleCubicNormalizedGapDeriv_strictMonoOn_Icc_zero_393_200 :
    StrictMonoOn middleCubicNormalizedGapDeriv (Icc 0 (393 / 200)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSecondDeriv_pos_of_le_393_200 hx.1 hx.2.le

/-- The first derivative of the normalized gap is strictly decreasing on the
refined rational interval `[983/500, ∞)`. -/
theorem middleCubicNormalizedGapDeriv_strictAntiOn_Ici_983_500 :
    StrictAntiOn middleCubicNormalizedGapDeriv (Ici (983 / 500)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapSecondDeriv) ?_ ?_ ?_
  · intro x hx
    change 983 / 500 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 983 / 500 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 983 / 500 < x at hx
    exact middleCubicNormalizedGapSecondDeriv_neg_of_ge_983_500 hx.le

/-- The second derivative of the normalized gap is strictly decreasing on the
refined rational interval `[0, 2923/1000]`. -/
theorem middleCubicNormalizedGapSecondDeriv_strictAntiOn_Icc_zero_2923_1000 :
    StrictAntiOn middleCubicNormalizedGapSecondDeriv (Icc 0 (2923 / 1000)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirdDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapThirdDeriv_neg_of_le_2923_1000 hx.1 hx.2.le

/-- The second derivative of the normalized gap is strictly increasing on the
refined rational interval `[731/250, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_strictMonoOn_Ici_731_250 :
    StrictMonoOn middleCubicNormalizedGapSecondDeriv (Ici (731 / 250)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirdDeriv) ?_ ?_ ?_
  · intro x hx
    change 731 / 250 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 731 / 250 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 731 / 250 < x at hx
    exact middleCubicNormalizedGapThirdDeriv_pos_of_ge_731_250 hx.le

/-- The third derivative of the normalized gap is strictly increasing on
`[0, 31/8]`. -/
theorem middleCubicNormalizedGapThirdDeriv_strictMonoOn_Icc_zero_31_8 :
    StrictMonoOn middleCubicNormalizedGapThirdDeriv (Icc 0 (31 / 8)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFourthDeriv_pos_of_le_31_8 hx.1.le hx.2.le

/-- The third derivative of the normalized gap is strictly decreasing on
`[4, ∞)`. -/
theorem middleCubicNormalizedGapThirdDeriv_strictAntiOn_Ici_four :
    StrictAntiOn middleCubicNormalizedGapThirdDeriv (Ici 4) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourthDeriv) ?_ ?_ ?_
  · intro x hx
    change 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 4 < x at hx
    exact middleCubicNormalizedGapFourthDeriv_neg_of_ge_four (by linarith)

/-- The second derivative of the normalized gap is convex on `[0, 31/8]`. -/
theorem middleCubicNormalizedGapSecondDeriv_convexOn_Icc_zero_31_8 :
    ConvexOn ℝ (Icc 0 (31 / 8)) middleCubicNormalizedGapSecondDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirdDeriv)
    (f'' := middleCubicNormalizedGapFourthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFourthDeriv_pos_of_le_31_8 hx.1.le hx.2.le).le

/-- The second derivative of the normalized gap is concave on `[4, ∞)`. -/
theorem middleCubicNormalizedGapSecondDeriv_concaveOn_Ici_four :
    ConcaveOn ℝ (Ici 4) middleCubicNormalizedGapSecondDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirdDeriv)
    (f'' := middleCubicNormalizedGapFourthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 4 < x at hx
    exact (middleCubicNormalizedGapFourthDeriv_neg_of_ge_four hx.le).le

private lemma fourth_gapSqrt_three_fifths :
    Real.sqrt ((3 / 5 : ℝ) ^ 2 + 3 / 5 + 1) = 7 / 5 := by
  rw [show (3 / 5 : ℝ) ^ 2 + 3 / 5 + 1 = (7 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fourth_gapSqrt_five_thirds :
    Real.sqrt ((5 / 3 : ℝ) ^ 2 + 5 / 3 + 1) = 7 / 3 := by
  rw [show (5 / 3 : ℝ) ^ 2 + 5 / 3 + 1 = (7 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fourth_gapSqrt_seven_eighths :
    Real.sqrt ((7 / 8 : ℝ) ^ 2 + 7 / 8 + 1) = 13 / 8 := by
  rw [show (7 / 8 : ℝ) ^ 2 + 7 / 8 + 1 = (13 / 8) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fourth_gapSqrt_eight_sevenths :
    Real.sqrt ((8 / 7 : ℝ) ^ 2 + 8 / 7 + 1) = 13 / 7 := by
  rw [show (8 / 7 : ℝ) ^ 2 + 8 / 7 + 1 = (13 / 7) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fourth_gapSqrt_five_sixteenths :
    Real.sqrt ((5 / 16 : ℝ) ^ 2 + 5 / 16 + 1) = 19 / 16 := by
  rw [show (5 / 16 : ℝ) ^ 2 + 5 / 16 + 1 = (19 / 16) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fourth_gapSqrt_eleven_twentyfourths :
    Real.sqrt ((11 / 24 : ℝ) ^ 2 + 11 / 24 + 1) = 31 / 24 := by
  rw [show (11 / 24 : ℝ) ^ 2 + 11 / 24 + 1 = (31 / 24) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fourth derivative at the rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapFourthDeriv_three_fifths :
    middleCubicNormalizedGapFourthDeriv (3 / 5) = 2690028125 / 1686616064 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_three_fifths]
  norm_num

/-- Exact fourth derivative at the rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapFourthDeriv_five_thirds :
    middleCubicNormalizedGapFourthDeriv (5 / 3) = 103418613 / 1686616064 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_five_thirds]
  norm_num

/-- Exact fourth derivative at the rational root ratio `7/8`. -/
theorem middleCubicNormalizedGapFourthDeriv_seven_eighths :
    middleCubicNormalizedGapFourthDeriv (7 / 8) =
      29920502480896 / 47649655096875 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_seven_eighths]
  norm_num

/-- Exact fourth derivative at the rational root ratio `8/7`. -/
theorem middleCubicNormalizedGapFourthDeriv_eight_sevenths :
    middleCubicNormalizedGapFourthDeriv (8 / 7) =
      103321334168843 / 381197240775000 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_eight_sevenths]
  norm_num

/-- Exact fourth derivative at the fresh rational root ratio `5/16`. -/
theorem middleCubicNormalizedGapFourthDeriv_five_sixteenths :
    middleCubicNormalizedGapFourthDeriv (5 / 16) =
      16870265048793088 / 3650662463121639 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_five_sixteenths]
  norm_num

/-- Exact fourth derivative at the fresh rational root ratio `11/24`. -/
theorem middleCubicNormalizedGapFourthDeriv_eleven_twentyfourths :
    middleCubicNormalizedGapFourthDeriv (11 / 24) =
      3843138968336203776 / 1445014079261178125 := by
  unfold middleCubicNormalizedGapFourthDeriv
  rw [fourth_gapSqrt_eleven_twentyfourths]
  norm_num

/-- Exact fourth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapFourthDeriv_one :
    middleCubicNormalizedGapFourthDeriv 1 = 35 * Real.sqrt 3 / 144 := by
  unfold middleCubicNormalizedGapFourthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Exact fourth derivative at the rational root ratio `4`. -/
theorem middleCubicNormalizedGapFourthDeriv_four :
    middleCubicNormalizedGapFourthDeriv 4 =
      -8893 * Real.sqrt 21 / 540225000 := by
  unfold middleCubicNormalizedGapFourthDeriv
  have hs : Real.sqrt 21 ≠ 0 := by positivity
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Exact unique zero bracket for the second derivative: `g''` has exactly
one zero, and it lies strictly between `393/200` and `983/500`. -/
theorem existsUnique_middleCubicNormalizedGapSecondDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (393 / 200) (983 / 500) ∧
      middleCubicNormalizedGapSecondDeriv r = 0 := by
  have ha : (393 / 200 : ℝ) ≤ 983 / 500 := by norm_num
  have hcont : ContinuousOn middleCubicNormalizedGapSecondDeriv
      (Icc (393 / 200) (983 / 500)) := by
    intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSecondDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hfa : 0 < middleCubicNormalizedGapSecondDeriv (393 / 200) :=
    middleCubicNormalizedGapSecondDeriv_pos_of_le_393_200 (by norm_num) le_rfl
  have hfb : middleCubicNormalizedGapSecondDeriv (983 / 500) < 0 :=
    middleCubicNormalizedGapSecondDeriv_neg_of_ge_983_500 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (middleCubicNormalizedGapSecondDeriv (983 / 500))
      (middleCubicNormalizedGapSecondDeriv (393 / 200)) := ⟨hfb, hfa⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo' ha hcont hmem
  refine ⟨x, ⟨hxmem, hxval⟩, ?_⟩
  intro y hy
  have hanti := middleCubicNormalizedGapSecondDeriv_strictAntiOn_Icc_zero_2923_1000
  have hxI : x ∈ Icc 0 (2923 / 1000) :=
    ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩
  have hyI : y ∈ Icc 0 (2923 / 1000) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hanti hyI hxI hlt
    rw [hy.2, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hanti hxI hyI hgt
    rw [hxval, hy.2] at h
    exact absurd h (lt_irrefl 0)

/-- Exact unique zero bracket for the third derivative: `g'''` has exactly
one zero, and it lies strictly between `2923/1000` and `731/250`. -/
theorem existsUnique_middleCubicNormalizedGapThirdDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (2923 / 1000) (731 / 250) ∧
      middleCubicNormalizedGapThirdDeriv r = 0 := by
  have ha : (2923 / 1000 : ℝ) ≤ 731 / 250 := by norm_num
  have hcont : ContinuousOn middleCubicNormalizedGapThirdDeriv
      (Icc (2923 / 1000) (731 / 250)) := by
    intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hfa : middleCubicNormalizedGapThirdDeriv (2923 / 1000) < 0 :=
    middleCubicNormalizedGapThirdDeriv_neg_of_le_2923_1000 (by norm_num) le_rfl
  have hfb : 0 < middleCubicNormalizedGapThirdDeriv (731 / 250) :=
    middleCubicNormalizedGapThirdDeriv_pos_of_ge_731_250 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (middleCubicNormalizedGapThirdDeriv (2923 / 1000))
      (middleCubicNormalizedGapThirdDeriv (731 / 250)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  refine ⟨x, ⟨hxmem, hxval⟩, ?_⟩
  intro y hy
  have hmono := middleCubicNormalizedGapThirdDeriv_strictMonoOn_Icc_zero_31_8
  have hxI : x ∈ Icc 0 (31 / 8) :=
    ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩
  have hyI : y ∈ Icc 0 (31 / 8) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hy.2, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxval, hy.2] at h
    exact absurd h (lt_irrefl 0)

/-- Existence of a zero of the fourth derivative between `31/8` and `4`. -/
theorem exists_middleCubicNormalizedGapFourthDeriv_eq_zero :
    ∃ r : ℝ, r ∈ Ioo (31 / 8) 4 ∧
      middleCubicNormalizedGapFourthDeriv r = 0 := by
  have ha : (31 / 8 : ℝ) ≤ 4 := by norm_num
  have hcont : ContinuousOn middleCubicNormalizedGapFourthDeriv
      (Icc (31 / 8) 4) := by
    have hnum : Continuous (fun r : ℝ =>
        -64 * r ^ 7 + 16 * r ^ 6 + 456 * r ^ 5 + 1235 * r ^ 4 +
          1540 * r ^ 3 + 1194 * r ^ 2 + 524 * r + 139) := by continuity
    have hden : Continuous (fun r : ℝ =>
        8 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 *
          Real.sqrt (r ^ 2 + r + 1)) := by continuity
    unfold middleCubicNormalizedGapFourthDeriv
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hQ := fourth_gapRadicand_pos x
    have hs := Real.sqrt_pos.mpr hQ
    have h1 : 0 < (1 : ℝ) + x := by linarith
    positivity
  have hfa : 0 < middleCubicNormalizedGapFourthDeriv (31 / 8) :=
    middleCubicNormalizedGapFourthDeriv_pos_of_le_31_8 (by norm_num) le_rfl
  have hfb : middleCubicNormalizedGapFourthDeriv 4 < 0 :=
    middleCubicNormalizedGapFourthDeriv_neg_of_ge_four le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (middleCubicNormalizedGapFourthDeriv 4)
      (middleCubicNormalizedGapFourthDeriv (31 / 8)) := ⟨hfb, hfa⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo' ha hcont hmem
  exact ⟨x, hxmem, hxval⟩

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives

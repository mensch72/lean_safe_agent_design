import Trial.Power.OwnReference.MiddleCubicGapRatioSeventhDerivatives

/-!
# Eighth-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
eighth derivative

`g^(8)(r) = 105 * (-16384 r^15 - 12288 r^14 + 473088 r^13 + 2922752 r^12
  + 9222528 r^11 + 19084128 r^10 + 28163408 r^9 + 31087107 r^8
  + 26627688 r^7 + 18511972 r^6 + 10991640 r^5 + 5777826 r^4
  + 2617624 r^3 + 942756 r^2 + 234264 r + 32371) /
  (128 (1 + r)^9 (r^2 + r + 1)^7 sqrt (r^2 + r + 1))`.

The degree-fifteen numerator has rational sign certificates: it is positive
on `[0, 15/2]` and negative on `[31/4, ∞)`.  Consequently the seventh
derivative is strictly increasing on `[0, 15/2]` and strictly decreasing on
`[31/4, ∞)`, the sixth derivative is convex on `[0, 15/2]` and concave on
`[31/4, ∞)`, and the eighth derivative has a unique zero in
`(15/2, 31/4)` (the unique maximum of the seventh derivative on `[0, ∞)`).
We also record exact eighth-derivative values at `0`, `1`, and the fresh
Eisenstein ratios `13/35`, `35/13`, `16/39`, `39/16`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighthDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventhDerivatives

/-- The explicit eighth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapEighthDeriv (r : ℝ) : ℝ :=
  105 * (-16384 * r ^ 15 - 12288 * r ^ 14 + 473088 * r ^ 13 +
      2922752 * r ^ 12 + 9222528 * r ^ 11 + 19084128 * r ^ 10 +
      28163408 * r ^ 9 + 31087107 * r ^ 8 + 26627688 * r ^ 7 +
      18511972 * r ^ 6 + 10991640 * r ^ 5 + 5777826 * r ^ 4 +
      2617624 * r ^ 3 + 942756 * r ^ 2 + 234264 * r + 32371) /
    (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma eighth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_eighth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_eighth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_eighth_gapRadicand r).sqrt (eighth_gapRadicand_pos r).ne'

private noncomputable def eighthSeventhNumPolynomial : Polynomial ℝ :=
  Polynomial.C 1024 * Polynomial.X ^ 13 + Polynomial.C 512 * Polynomial.X ^ 12 -
    Polynomial.C 22656 * Polynomial.X ^ 11 - Polynomial.C 119872 * Polynomial.X ^ 10 -
    Polynomial.C 323000 * Polynomial.X ^ 9 - Polynomial.C 567852 * Polynomial.X ^ 8 -
    Polynomial.C 705759 * Polynomial.X ^ 7 - Polynomial.C 651639 * Polynomial.X ^ 6 -
    Polynomial.C 462711 * Polynomial.X ^ 5 - Polynomial.C 262927 * Polynomial.X ^ 4 -
    Polynomial.C 122021 * Polynomial.X ^ 3 - Polynomial.C 45789 * Polynomial.X ^ 2 -
    Polynomial.C 12365 * Polynomial.X - Polynomial.C 1969

private lemma eighth_seventhNum_eval (x : ℝ) :
    105 * eighthSeventhNumPolynomial.eval x =
      105 * (1024 * x ^ 13 + 512 * x ^ 12 - 22656 * x ^ 11 -
        119872 * x ^ 10 - 323000 * x ^ 9 - 567852 * x ^ 8 - 705759 * x ^ 7 -
        651639 * x ^ 6 - 462711 * x ^ 5 - 262927 * x ^ 4 - 122021 * x ^ 3 -
        45789 * x ^ 2 - 12365 * x - 1969) := by
  simp [eighthSeventhNumPolynomial]

private lemma eighth_seventhNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 105 * (1024 * x ^ 13 + 512 * x ^ 12 - 22656 * x ^ 11 -
        119872 * x ^ 10 - 323000 * x ^ 9 - 567852 * x ^ 8 - 705759 * x ^ 7 -
        651639 * x ^ 6 - 462711 * x ^ 5 - 262927 * x ^ 4 - 122021 * x ^ 3 -
        45789 * x ^ 2 - 12365 * x - 1969))
      (105 * (13312 * r ^ 12 + 6144 * r ^ 11 - 249216 * r ^ 10 -
        1198720 * r ^ 9 - 2907000 * r ^ 8 - 4542816 * r ^ 7 -
        4940313 * r ^ 6 - 3909834 * r ^ 5 - 2313555 * r ^ 4 -
        1051708 * r ^ 3 - 366063 * r ^ 2 - 91578 * r - 12365)) r := by
  have h := (eighthSeventhNumPolynomial.hasDerivAt r).const_mul 105
  have hfun : (fun x : ℝ => 105 * eighthSeventhNumPolynomial.eval x) =
      (fun x : ℝ => 105 * (1024 * x ^ 13 + 512 * x ^ 12 - 22656 * x ^ 11 -
        119872 * x ^ 10 - 323000 * x ^ 9 - 567852 * x ^ 8 - 705759 * x ^ 7 -
        651639 * x ^ 6 - 462711 * x ^ 5 - 262927 * x ^ 4 - 122021 * x ^ 3 -
        45789 * x ^ 2 - 12365 * x - 1969)) := by
    funext x
    exact eighth_seventhNum_eval x
  rw [hfun] at h
  convert h using 1
  simp [eighthSeventhNumPolynomial]
  ring

private lemma eighth_seventhDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 64 * (1 + x) ^ 8 * (x ^ 2 + x + 1) ^ 6 *
        Real.sqrt (x ^ 2 + x + 1))
      (64 * ((8 * (1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 6 +
          (1 + r) ^ 8 * (6 * (r ^ 2 + r + 1) ^ 5 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        64 * ((1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow8 : HasDerivAt (fun x : ℝ => (1 + x) ^ 8) (8 * (1 + r) ^ 7) r := by
    convert hone.pow 8 using 1
    norm_num
  have hQ := hasDerivAt_eighth_gapRadicand r
  have hQ6 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 6)
      (6 * (r ^ 2 + r + 1) ^ 5 * (2 * r + 1)) r := by
    convert hQ.pow 6 using 1
  have hsqrt := hasDerivAt_eighth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 8 * (x ^ 2 + x + 1) ^ 6)
      (8 * (1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 6 +
        (1 + r) ^ 8 * (6 * (r ^ 2 + r + 1) ^ 5 * (2 * r + 1))) r :=
    hpow8.mul hQ6
  have h := (hprod.const_mul 64).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit seventh-derivative function has the stated eighth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapSeventhDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapSeventhDeriv
      (middleCubicNormalizedGapEighthDeriv r) r := by
  have hN := eighth_seventhNumerator_hasDerivAt r
  have hD := eighth_seventhDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (eighth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapSeventhDeriv middleCubicNormalizedGapEighthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (eighth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit seventh-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapSeventhDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapSeventhDeriv r =
      middleCubicNormalizedGapEighthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hr).deriv

/-- The genuine eighth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv (deriv (deriv
        middleCubicNormalizedGapOfRatio)))))))
      (middleCubicNormalizedGapEighthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The eighth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv
      (deriv middleCubicNormalizedGapOfRatio))))))) r =
      middleCubicNormalizedGapEighthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private def eighthNumPoly (r : ℝ) : ℝ :=
  -16384 * r ^ 15 - 12288 * r ^ 14 + 473088 * r ^ 13 +
    2922752 * r ^ 12 + 9222528 * r ^ 11 + 19084128 * r ^ 10 +
    28163408 * r ^ 9 + 31087107 * r ^ 8 + 26627688 * r ^ 7 +
    18511972 * r ^ 6 + 10991640 * r ^ 5 + 5777826 * r ^ 4 +
    2617624 * r ^ 3 + 942756 * r ^ 2 + 234264 * r + 32371

private lemma eighth_gapNumerator_pos_of_le_15_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 15 / 2) :
    0 < eighthNumPoly r := by
  have hrep :
      eighthNumPoly r =
        (1 / 437893890380859375 : ℝ) *
          (1060732928 * (15 / 2 - r) ^ 15 +
            73483714560 * r * (15 / 2 - r) ^ 14 +
            2655082905600 * r ^ 2 * (15 / 2 - r) ^ 13 +
            64497727406080 * r ^ 3 * (15 / 2 - r) ^ 12 +
            1191221433569280 * r ^ 4 * (15 / 2 - r) ^ 11 +
            18082666918170624 * r ^ 5 * (15 / 2 - r) ^ 10 +
            235704232219473920 * r ^ 6 * (15 / 2 - r) ^ 9 +
            2640141559171584000 * r ^ 7 * (15 / 2 - r) ^ 8 +
            24657493970055807360 * r ^ 8 * (15 / 2 - r) ^ 7 +
            184467923707031557760 * r ^ 9 * (15 / 2 - r) ^ 6 +
            1063359495433464046464 * r ^ 10 * (15 / 2 - r) ^ 5 +
            4530607227251618655360 * r ^ 11 * (15 / 2 - r) ^ 4 +
            13478946685073083446400 * r ^ 12 * (15 / 2 - r) ^ 3 +
            25254275423351319569280 * r ^ 13 * (15 / 2 - r) ^ 2 +
            23113270215860663844480 * r ^ 14 * (15 / 2 - r) +
            534008425339793168768 * r ^ 15) := by
    unfold eighthNumPoly
    ring
  have hc : 0 ≤ (15 / 2 : ℝ) - r := by linarith
  have hsum :
      0 < 1060732928 * (15 / 2 - r) ^ 15 +
        73483714560 * r * (15 / 2 - r) ^ 14 +
        2655082905600 * r ^ 2 * (15 / 2 - r) ^ 13 +
        64497727406080 * r ^ 3 * (15 / 2 - r) ^ 12 +
        1191221433569280 * r ^ 4 * (15 / 2 - r) ^ 11 +
        18082666918170624 * r ^ 5 * (15 / 2 - r) ^ 10 +
        235704232219473920 * r ^ 6 * (15 / 2 - r) ^ 9 +
        2640141559171584000 * r ^ 7 * (15 / 2 - r) ^ 8 +
        24657493970055807360 * r ^ 8 * (15 / 2 - r) ^ 7 +
        184467923707031557760 * r ^ 9 * (15 / 2 - r) ^ 6 +
        1063359495433464046464 * r ^ 10 * (15 / 2 - r) ^ 5 +
        4530607227251618655360 * r ^ 11 * (15 / 2 - r) ^ 4 +
        13478946685073083446400 * r ^ 12 * (15 / 2 - r) ^ 3 +
        25254275423351319569280 * r ^ 13 * (15 / 2 - r) ^ 2 +
        23113270215860663844480 * r ^ 14 * (15 / 2 - r) +
        534008425339793168768 * r ^ 15 := by
    rcases eq_or_lt_of_le hr with h0 | hpos
    · subst r
      norm_num
    · positivity
  rw [hrep]
  exact mul_pos (by norm_num) hsum

private lemma eighth_gapNumerator_neg_of_ge_31_4 {r : ℝ}
    (hr : 31 / 4 ≤ r) :
    eighthNumPoly r < 0 := by
  let t : ℝ := 4 * r - 31
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith
  have hrep :
      -eighthNumPoly r =
        (1 / 1073741824 : ℝ) *
          (9953683708530648641568768 +
            40824909959962410415964160 * t +
            16097340046571794306990080 * t ^ 2 +
            3057725049897375658229760 * t ^ 3 +
            360971027132935660093440 * t ^ 4 +
            29420350025481019441152 * t ^ 5 +
            1747908737807138488320 * t ^ 6 +
            77999527061408563200 * t ^ 7 +
            2654787318209740800 * t ^ 8 +
            69239035641839616 * t ^ 9 +
            1376843586306048 * t ^ 10 +
            20547438428160 * t ^ 11 +
            223144427520 * t ^ 12 +
            1666990080 * t ^ 13 +
            7667712 * t ^ 14 +
            16384 * t ^ 15) := by
    unfold eighthNumPoly
    dsimp [t]
    ring
  have hpos : 0 < -eighthNumPoly r := by
    rw [hrep]
    positivity
  linarith

private lemma eighthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := eighth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

/-- A rational eighth-order sign certificate: the eighth derivative is
strictly positive throughout `[0, 15/2]`. -/
theorem middleCubicNormalizedGapEighthDeriv_pos_of_le_15_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 15 / 2) :
    0 < middleCubicNormalizedGapEighthDeriv r := by
  have hnum : 0 < eighthNumPoly r :=
    eighth_gapNumerator_pos_of_le_15_2 hr hrle
  unfold middleCubicNormalizedGapEighthDeriv
  change 0 < 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum) (eighthGapDenominator_pos hr)

/-- A rational eighth-order sign certificate: the eighth derivative is
strictly negative throughout `[31/4, ∞)`. -/
theorem middleCubicNormalizedGapEighthDeriv_neg_of_ge_31_4 {r : ℝ}
    (hr : 31 / 4 ≤ r) :
    middleCubicNormalizedGapEighthDeriv r < 0 := by
  have hnum : eighthNumPoly r < 0 :=
    eighth_gapNumerator_neg_of_ge_31_4 hr
  unfold middleCubicNormalizedGapEighthDeriv
  change 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (eighthGapDenominator_pos (by linarith))

/-- The seventh derivative of the normalized gap is strictly increasing on
`[0, 15/2]`. -/
theorem middleCubicNormalizedGapSeventhDeriv_strictMonoOn_Icc_zero_15_2 :
    StrictMonoOn middleCubicNormalizedGapSeventhDeriv (Icc 0 (15 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapEighthDeriv_pos_of_le_15_2 hx.1.le hx.2.le

/-- The seventh derivative of the normalized gap is strictly decreasing on
`[31/4, ∞)`. -/
theorem middleCubicNormalizedGapSeventhDeriv_strictAntiOn_Ici_31_4 :
    StrictAntiOn middleCubicNormalizedGapSeventhDeriv (Ici (31 / 4)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_
  · intro x hx
    change 31 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 31 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 31 / 4 < x at hx
    exact middleCubicNormalizedGapEighthDeriv_neg_of_ge_31_4 hx.le

/-- The sixth derivative of the normalized gap is convex on `[0, 15/2]`. -/
theorem middleCubicNormalizedGapSixthDeriv_convexOn_Icc_zero_15_2 :
    ConvexOn ℝ (Icc 0 (15 / 2)) middleCubicNormalizedGapSixthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventhDeriv)
    (f'' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapEighthDeriv_pos_of_le_15_2 hx.1.le hx.2.le).le

/-- The sixth derivative of the normalized gap is concave on `[31/4, ∞)`. -/
theorem middleCubicNormalizedGapSixthDeriv_concaveOn_Ici_31_4 :
    ConcaveOn ℝ (Ici (31 / 4)) middleCubicNormalizedGapSixthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventhDeriv)
    (f'' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 31 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 31 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 31 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 31 / 4 < x at hx
    exact (middleCubicNormalizedGapEighthDeriv_neg_of_ge_31_4 hx.le).le

private def eighthNumPolyDeriv (r : ℝ) : ℝ :=
  -245760 * r ^ 14 - 172032 * r ^ 13 + 6150144 * r ^ 12 +
    35073024 * r ^ 11 + 101447808 * r ^ 10 + 190841280 * r ^ 9 +
    253470672 * r ^ 8 + 248696856 * r ^ 7 + 186393816 * r ^ 6 +
    111071832 * r ^ 5 + 54958200 * r ^ 4 + 23111304 * r ^ 3 +
    7852872 * r ^ 2 + 1885512 * r + 234264

private noncomputable def eighthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-16384) * Polynomial.X ^ 15 - Polynomial.C 12288 * Polynomial.X ^ 14 +
    Polynomial.C 473088 * Polynomial.X ^ 13 + Polynomial.C 2922752 * Polynomial.X ^ 12 +
    Polynomial.C 9222528 * Polynomial.X ^ 11 + Polynomial.C 19084128 * Polynomial.X ^ 10 +
    Polynomial.C 28163408 * Polynomial.X ^ 9 + Polynomial.C 31087107 * Polynomial.X ^ 8 +
    Polynomial.C 26627688 * Polynomial.X ^ 7 + Polynomial.C 18511972 * Polynomial.X ^ 6 +
    Polynomial.C 10991640 * Polynomial.X ^ 5 + Polynomial.C 5777826 * Polynomial.X ^ 4 +
    Polynomial.C 2617624 * Polynomial.X ^ 3 + Polynomial.C 942756 * Polynomial.X ^ 2 +
    Polynomial.C 234264 * Polynomial.X + Polynomial.C 32371

private lemma eighth_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt eighthNumPoly (eighthNumPolyDeriv r) r := by
  have h := eighthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => eighthGapNumPolynomial.eval x) = eighthNumPoly := by
    funext x
    simp [eighthGapNumPolynomial, eighthNumPoly]
  rw [hfun] at h
  convert h using 1
  simp [eighthGapNumPolynomial, eighthNumPolyDeriv]
  ring

private lemma eighth_gapNumeratorDeriv_neg_of_ge_15_2 {r : ℝ}
    (hr : 15 / 2 ≤ r) :
    eighthNumPolyDeriv r < 0 := by
  let t : ℝ := 2 * r - 15
  have ht : 0 ≤ t := by
    dsimp [t]
    linarith
  have hrep :
      -eighthNumPolyDeriv r =
        (1 / 16384 : ℝ) *
          (1006876255717584420864 +
            2153427759449063924736 * t +
            1373784108706862619648 * t ^ 2 +
            463936168134849297408 * t ^ 3 +
            99758818600251110400 * t ^ 4 +
            14891131193878680576 * t ^ 5 +
            1615884903475928064 * t ^ 6 +
            130644497842025472 * t ^ 7 +
            7952736620731392 * t ^ 8 +
            364087550883840 * t ^ 9 +
            12372911265792 * t ^ 10 +
            303245795328 * t ^ 11 +
            5074427904 * t ^ 12 +
            51953664 * t ^ 13 +
            245760 * t ^ 14) := by
    unfold eighthNumPolyDeriv
    dsimp [t]
    ring
  have hpos : 0 < -eighthNumPolyDeriv r := by
    rw [hrep]
    positivity
  linarith

private lemma eighth_gapNumerator_strictAntiOn_Ici_15_2 :
    StrictAntiOn eighthNumPoly (Ici (15 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := eighthNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (eighth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (eighth_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 15 / 2 < x at hx
    exact eighth_gapNumeratorDeriv_neg_of_ge_15_2 hx.le

private lemma eighthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapEighthDeriv r = 0 ↔ eighthNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapEighthDeriv at h
    change 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h105 | hN
      · norm_num at h105
      · exact hN
    · exact absurd hden (eighthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapEighthDeriv
    change 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The eighth derivative of the normalized gap has exactly one zero in
`(15/2, 31/4)`, the unique maximum of the seventh derivative on `[0, ∞)`. -/
theorem existsUnique_middleCubicNormalizedGapEighthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (15 / 2) (31 / 4) ∧
      middleCubicNormalizedGapEighthDeriv r = 0 := by
  have ha : (15 / 2 : ℝ) ≤ 31 / 4 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ => -eighthNumPoly x)
      (Icc (15 / 2) (31 / 4)) := by
    intro x hx
    exact (eighth_gapNumerator_hasDerivAt x).neg.continuousAt.continuousWithinAt
  have hfa : 0 < eighthNumPoly (15 / 2) :=
    eighth_gapNumerator_pos_of_le_15_2 (by norm_num) le_rfl
  have hfb : eighthNumPoly (31 / 4) < 0 :=
    eighth_gapNumerator_neg_of_ge_31_4 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (-eighthNumPoly (15 / 2)) (-eighthNumPoly (31 / 4)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : eighthNumPoly x = 0 := by linarith
  have hxzero : middleCubicNormalizedGapEighthDeriv x = 0 :=
    (eighthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyI : y ∈ Icc (15 / 2) (31 / 4) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  have hxI : x ∈ Icc (15 / 2) (31 / 4) := ⟨hxmem.1.le, hxmem.2.le⟩
  have hyN : eighthNumPoly y = 0 :=
    (eighthDeriv_eq_zero_iff (by linarith [hyI.1])).mp hy.2
  have hanti := eighth_gapNumerator_strictAntiOn_Ici_15_2
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have hyIci : y ∈ Ici (15 / 2) := hyI.1
    have hxIci : x ∈ Ici (15 / 2) := hxI.1
    have hgtN : eighthNumPoly x < eighthNumPoly y :=
      hanti hyIci hxIci hlt
    rw [hxN, hyN] at hgtN
    exact absurd hgtN (lt_irrefl 0)
  · exact heq
  · have hxIci : x ∈ Ici (15 / 2) := hxI.1
    have hyIci : y ∈ Ici (15 / 2) := hyI.1
    have hltN : eighthNumPoly y < eighthNumPoly x :=
      hanti hxIci hyIci hgt
    rw [hxN, hyN] at hltN
    exact absurd hltN (lt_irrefl 0)

private lemma eighthDeriv_pos_of_lt_zero {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (15 / 2) (31 / 4))
    (hNx0 : eighthNumPoly x0 = 0)
    (hr : 0 ≤ r) (hrx : r < x0) :
    0 < middleCubicNormalizedGapEighthDeriv r := by
  by_cases hle : r ≤ 15 / 2
  · exact middleCubicNormalizedGapEighthDeriv_pos_of_le_15_2 hr hle
  · have hr15 : 15 / 2 ≤ r := by linarith
    have hrIci : r ∈ Ici (15 / 2) := hr15
    have hxIci : x0 ∈ Ici (15 / 2) := hx0.1.le
    have hltN : eighthNumPoly x0 < eighthNumPoly r :=
      eighth_gapNumerator_strictAntiOn_Ici_15_2 hrIci hxIci hrx
    have hNpos : 0 < eighthNumPoly r := by linarith
    unfold middleCubicNormalizedGapEighthDeriv
    change 0 < 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1))
    exact div_pos (mul_pos (by norm_num) hNpos) (eighthGapDenominator_pos hr)

private lemma eighthDeriv_neg_of_gt_zero {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (15 / 2) (31 / 4))
    (hNx0 : eighthNumPoly x0 = 0)
    (hrx : x0 < r) :
    middleCubicNormalizedGapEighthDeriv r < 0 := by
  by_cases hge : 31 / 4 ≤ r
  · exact middleCubicNormalizedGapEighthDeriv_neg_of_ge_31_4 hge
  · have hr31 : r ≤ 31 / 4 := by linarith
    have hxIci : x0 ∈ Ici (15 / 2) := hx0.1.le
    have hrIci : r ∈ Ici (15 / 2) := le_trans hx0.1.le hrx.le
    have hltN : eighthNumPoly r < eighthNumPoly x0 :=
      eighth_gapNumerator_strictAntiOn_Ici_15_2 hxIci hrIci hrx
    have hNneg : eighthNumPoly r < 0 := by linarith
    unfold middleCubicNormalizedGapEighthDeriv
    change 105 * eighthNumPoly r /
      (128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hNneg)
      (eighthGapDenominator_pos (by linarith [hx0.1]))

/-- The seventh derivative has a unique global maximum on `[0, ∞)`, attained at
the unique zero of the eighth derivative in `(15/2, 31/4)`. -/
theorem existsUnique_isMaxOn_middleCubicNormalizedGapSeventhDeriv :
    ∃! r : ℝ, r ∈ Ici (0 : ℝ) ∧
      IsMaxOn middleCubicNormalizedGapSeventhDeriv (Ici (0 : ℝ)) r := by
  obtain ⟨x0, ⟨hx0mem, hx0zero⟩, _hx0uniq⟩ :=
    existsUnique_middleCubicNormalizedGapEighthDeriv_eq_zero
  have hx0pos : 0 < x0 := by linarith [hx0mem.1]
  have hNx0 : eighthNumPoly x0 = 0 :=
    (eighthDeriv_eq_zero_iff hx0pos.le).mp hx0zero
  have hmono : StrictMonoOn middleCubicNormalizedGapSeventhDeriv (Icc 0 x0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (f' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1.le).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact eighthDeriv_pos_of_lt_zero hx0mem hNx0 hx.1.le hx.2
  have hanti : StrictAntiOn middleCubicNormalizedGapSeventhDeriv (Ici x0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
      (f' := middleCubicNormalizedGapEighthDeriv) ?_ ?_ ?_
    · intro x hx
      change x0 ≤ x at hx
      exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
        (by linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      change x0 < x at hx
      exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
        (by linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      change x0 < x at hx
      exact eighthDeriv_neg_of_gt_zero hx0mem hNx0 hx
  have hmax : IsMaxOn middleCubicNormalizedGapSeventhDeriv (Ici (0 : ℝ)) x0 := by
    intro y hy
    change 0 ≤ y at hy
    rcases lt_trichotomy y x0 with hlt | heq | hgt
    · have hyI : y ∈ Icc 0 x0 := ⟨hy, hlt.le⟩
      have hxI : x0 ∈ Icc 0 x0 := ⟨hx0pos.le, le_rfl⟩
      exact (hmono hyI hxI hlt).le
    · subst y
      change middleCubicNormalizedGapSeventhDeriv x0 ≤ middleCubicNormalizedGapSeventhDeriv x0
      exact le_rfl
    · have hxI : x0 ∈ Ici x0 := by
        change x0 ≤ x0
        exact le_rfl
      have hyI : y ∈ Ici x0 := hgt.le
      exact (hanti hxI hyI hgt).le
  refine ⟨x0, ⟨hx0pos.le, hmax⟩, ?_⟩
  intro z hz
  obtain ⟨hzmem, hzmax⟩ := hz
  change 0 ≤ z at hzmem
  rcases lt_trichotomy z x0 with hlt | heq | hgt
  · have hzI : z ∈ Icc 0 x0 := ⟨hzmem, hlt.le⟩
    have hxI : x0 ∈ Icc 0 x0 := ⟨hx0pos.le, le_rfl⟩
    have hltf : middleCubicNormalizedGapSeventhDeriv z <
        middleCubicNormalizedGapSeventhDeriv x0 := hmono hzI hxI hlt
    have hlef : middleCubicNormalizedGapSeventhDeriv x0 ≤
        middleCubicNormalizedGapSeventhDeriv z := hzmax hx0pos.le
    exact absurd hlef (not_le.mpr hltf)
  · exact heq
  · have hxI : x0 ∈ Ici x0 := by
        change x0 ≤ x0
        exact le_rfl
    have hzI : z ∈ Ici x0 := hgt.le
    have hltf : middleCubicNormalizedGapSeventhDeriv z <
        middleCubicNormalizedGapSeventhDeriv x0 := hanti hxI hzI hgt
    have hlef : middleCubicNormalizedGapSeventhDeriv x0 ≤
        middleCubicNormalizedGapSeventhDeriv z := hzmax hx0pos.le
    exact absurd hlef (not_le.mpr hltf)

private lemma eighth_gapSqrt_thirteen_thirtyfifths :
    Real.sqrt ((13 / 35 : ℝ) ^ 2 + 13 / 35 + 1) = 43 / 35 := by
  rw [show (13 / 35 : ℝ) ^ 2 + 13 / 35 + 1 = (43 / 35) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eighth_gapSqrt_thirtyfive_thirteenths :
    Real.sqrt ((35 / 13 : ℝ) ^ 2 + 35 / 13 + 1) = 43 / 13 := by
  rw [show (35 / 13 : ℝ) ^ 2 + 35 / 13 + 1 = (43 / 13) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eighth_gapSqrt_sixteen_thirtyninths :
    Real.sqrt ((16 / 39 : ℝ) ^ 2 + 16 / 39 + 1) = 49 / 39 := by
  rw [show (16 / 39 : ℝ) ^ 2 + 16 / 39 + 1 = (49 / 39) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eighth_gapSqrt_thirtynine_sixteenths :
    Real.sqrt ((39 / 16 : ℝ) ^ 2 + 39 / 16 + 1) = 49 / 16 := by
  rw [show (39 / 16 : ℝ) ^ 2 + 39 / 16 + 1 = (49 / 16) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eighth derivative at `0`. -/
theorem middleCubicNormalizedGapEighthDeriv_zero :
    middleCubicNormalizedGapEighthDeriv 0 = 3398955 / 128 := by
  unfold middleCubicNormalizedGapEighthDeriv
  norm_num

/-- Exact eighth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapEighthDeriv_one :
    middleCubicNormalizedGapEighthDeriv 1 = 264425 * Real.sqrt 3 / 6912 := by
  unfold middleCubicNormalizedGapEighthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Exact eighth derivative at the fresh Eisenstein root ratio `13/35`. -/
theorem middleCubicNormalizedGapEighthDeriv_thirteen_thirtyfifths :
    middleCubicNormalizedGapEighthDeriv (13 / 35) =
      8074650486298965212730105540973935546875 /
        5595472298791507430779766089829056512 := by
  unfold middleCubicNormalizedGapEighthDeriv
  rw [eighth_gapSqrt_thirteen_thirtyfifths]
  norm_num

/-- Exact eighth derivative at the fresh Eisenstein root ratio `35/13`. -/
theorem middleCubicNormalizedGapEighthDeriv_thirtyfive_thirteenths :
    middleCubicNormalizedGapEighthDeriv (35 / 13) =
      1020109481809879611765654570646037195 /
        5595472298791507430779766089829056512 := by
  unfold middleCubicNormalizedGapEighthDeriv
  rw [eighth_gapSqrt_thirtyfive_thirteenths]
  norm_num

/-- Exact eighth derivative at the fresh Eisenstein root ratio `16/39`. -/
theorem middleCubicNormalizedGapEighthDeriv_sixteen_thirtyninths :
    middleCubicNormalizedGapEighthDeriv (16 / 39) =
      430958623859913846484705004569467363071972889 /
        379618467107864848213237307880771850000000 := by
  unfold middleCubicNormalizedGapEighthDeriv
  rw [eighth_gapSqrt_sixteen_thirtyninths]
  norm_num

/-- Exact eighth derivative at the fresh Eisenstein root ratio `39/16`. -/
theorem middleCubicNormalizedGapEighthDeriv_thirtynine_sixteenths :
    middleCubicNormalizedGapEighthDeriv (39 / 16) =
      1144486248550084905622092779823455797248 /
        2965769274280194126665916467818530078125 := by
  unfold middleCubicNormalizedGapEighthDeriv
  rw [eighth_gapSqrt_thirtynine_sixteenths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighthDerivatives

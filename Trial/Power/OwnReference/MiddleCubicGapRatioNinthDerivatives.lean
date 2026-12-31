import Trial.Power.OwnReference.MiddleCubicGapRatioEighthDerivatives

/-!
# Ninth-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
ninth derivative

`g^(9)(r) = 945 * (32768 r^17 + 32768 r^16 - 1196032 r^15 - 8458240 r^14
  - 30553600 r^13 - 72604672 r^12 - 123582592 r^11 - 157634992 r^10
  - 155874325 r^9 - 124727315 r^8 - 86154884 r^7 - 55285964 r^6
  - 33582854 r^5 - 18142970 r^4 - 7930580 r^3 - 2582060 r^2
  - 562445 r - 66635) /
  (256 (1 + r)^10 (r^2 + r + 1)^8 sqrt (r^2 + r + 1))`.

The degree-seventeen numerator is negative on `[0, 17/2]` and positive on
`[35/4, ∞)`, by exact shifted-polynomial certificates. Consequently the eighth
derivative is strictly decreasing on the first interval and strictly increasing
on the second, with the corresponding concavity/convexity refinements for the
seventh derivative. The ninth derivative has a unique zero in `(17/2, 35/4)`.
We also record exact values at `0`, `1`, and the fresh Eisenstein ratios
`9/56`, `56/9`, `32/45`, `45/32`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNinthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighthDerivatives

/-- The explicit ninth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapNinthDeriv (r : ℝ) : ℝ :=
  945 * (32768 * r ^ 17 + 32768 * r ^ 16 - 1196032 * r ^ 15 -
      8458240 * r ^ 14 - 30553600 * r ^ 13 - 72604672 * r ^ 12 -
      123582592 * r ^ 11 - 157634992 * r ^ 10 - 155874325 * r ^ 9 -
      124727315 * r ^ 8 - 86154884 * r ^ 7 - 55285964 * r ^ 6 -
      33582854 * r ^ 5 - 18142970 * r ^ 4 - 7930580 * r ^ 3 -
      2582060 * r ^ 2 - 562445 * r - 66635) /
    (256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma ninth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_ninth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_ninth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_ninth_gapRadicand r).sqrt (ninth_gapRadicand_pos r).ne'

private noncomputable def ninthEighthNumPolynomial : Polynomial ℝ :=
  -Polynomial.C 16384 * Polynomial.X ^ 15 - Polynomial.C 12288 * Polynomial.X ^ 14 +
    Polynomial.C 473088 * Polynomial.X ^ 13 +
    Polynomial.C 2922752 * Polynomial.X ^ 12 +
    Polynomial.C 9222528 * Polynomial.X ^ 11 +
    Polynomial.C 19084128 * Polynomial.X ^ 10 +
    Polynomial.C 28163408 * Polynomial.X ^ 9 +
    Polynomial.C 31087107 * Polynomial.X ^ 8 +
    Polynomial.C 26627688 * Polynomial.X ^ 7 +
    Polynomial.C 18511972 * Polynomial.X ^ 6 +
    Polynomial.C 10991640 * Polynomial.X ^ 5 +
    Polynomial.C 5777826 * Polynomial.X ^ 4 +
    Polynomial.C 2617624 * Polynomial.X ^ 3 +
    Polynomial.C 942756 * Polynomial.X ^ 2 +
    Polynomial.C 234264 * Polynomial.X ^ 1 +
    Polynomial.C 32371

private lemma ninth_eighthNum_eval (x : ℝ) :
    105 * ninthEighthNumPolynomial.eval x =
      105 * (-16384 * x ^ 15 - 12288 * x ^ 14 + 473088 * x ^ 13 + 2922752 * x ^ 12 + 9222528 * x ^ 11 + 19084128 * x ^ 10 + 28163408 * x ^ 9 + 31087107 * x ^ 8 + 26627688 * x ^ 7 + 18511972 * x ^ 6 + 10991640 * x ^ 5 + 5777826 * x ^ 4 + 2617624 * x ^ 3 + 942756 * x ^ 2 + 234264 * x + 32371) := by
  simp [ninthEighthNumPolynomial]

private lemma ninth_eighthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 105 * (-16384 * x ^ 15 - 12288 * x ^ 14 + 473088 * x ^ 13 + 2922752 * x ^ 12 + 9222528 * x ^ 11 + 19084128 * x ^ 10 + 28163408 * x ^ 9 + 31087107 * x ^ 8 + 26627688 * x ^ 7 + 18511972 * x ^ 6 + 10991640 * x ^ 5 + 5777826 * x ^ 4 + 2617624 * x ^ 3 + 942756 * x ^ 2 + 234264 * x + 32371))
      (105 * (-245760 * r ^ 14 - 172032 * r ^ 13 + 6150144 * r ^ 12 + 35073024 * r ^ 11 + 101447808 * r ^ 10 + 190841280 * r ^ 9 + 253470672 * r ^ 8 + 248696856 * r ^ 7 + 186393816 * r ^ 6 + 111071832 * r ^ 5 + 54958200 * r ^ 4 + 23111304 * r ^ 3 + 7852872 * r ^ 2 + 1885512 * r + 234264)) r := by
  have h := (ninthEighthNumPolynomial.hasDerivAt r).const_mul 105
  have hfun : (fun x : ℝ => 105 * ninthEighthNumPolynomial.eval x) =
      (fun x : ℝ => 105 * (-16384 * x ^ 15 - 12288 * x ^ 14 + 473088 * x ^ 13 + 2922752 * x ^ 12 + 9222528 * x ^ 11 + 19084128 * x ^ 10 + 28163408 * x ^ 9 + 31087107 * x ^ 8 + 26627688 * x ^ 7 + 18511972 * x ^ 6 + 10991640 * x ^ 5 + 5777826 * x ^ 4 + 2617624 * x ^ 3 + 942756 * x ^ 2 + 234264 * x + 32371)) := by
    funext x
    exact ninth_eighthNum_eval x
  rw [hfun] at h
  convert h using 1
  simp [ninthEighthNumPolynomial]
  ring

private lemma ninth_eighthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 128 * (1 + x) ^ 9 * (x ^ 2 + x + 1) ^ 7 *
        Real.sqrt (x ^ 2 + x + 1))
      (128 * ((9 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 7 +
          (1 + r) ^ 9 * (7 * (r ^ 2 + r + 1) ^ 6 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        128 * ((1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow9 : HasDerivAt (fun x : ℝ => (1 + x) ^ 9) (9 * (1 + r) ^ 8) r := by
    convert hone.pow 9 using 1
    norm_num
  have hQ := hasDerivAt_ninth_gapRadicand r
  have hQ7 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 7)
      (7 * (r ^ 2 + r + 1) ^ 6 * (2 * r + 1)) r := by
    convert hQ.pow 7 using 1
  have hsqrt := hasDerivAt_ninth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 9 * (x ^ 2 + x + 1) ^ 7)
      (9 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 7 +
        (1 + r) ^ 9 * (7 * (r ^ 2 + r + 1) ^ 6 * (2 * r + 1))) r :=
    hpow9.mul hQ7
  have h := (hprod.const_mul 128).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit eighth-derivative function has the stated ninth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapEighthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapEighthDeriv
      (middleCubicNormalizedGapNinthDeriv r) r := by
  have hN := ninth_eighthNumerator_hasDerivAt r
  have hD := ninth_eighthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (ninth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      128 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 7 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapEighthDeriv middleCubicNormalizedGapNinthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (ninth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit eighth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapEighthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapEighthDeriv r =
      middleCubicNormalizedGapNinthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapEighthDeriv hr).deriv

/-- The genuine ninth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))
      (middleCubicNormalizedGapNinthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapEighthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The ninth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))) r =
      middleCubicNormalizedGapNinthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private def ninthNumPoly (r : ℝ) : ℝ :=
  32768 * r ^ 17 + 32768 * r ^ 16 - 1196032 * r ^ 15 - 8458240 * r ^ 14 - 30553600 * r ^ 13 - 72604672 * r ^ 12 - 123582592 * r ^ 11 - 157634992 * r ^ 10 - 155874325 * r ^ 9 - 124727315 * r ^ 8 - 86154884 * r ^ 7 - 55285964 * r ^ 6 - 33582854 * r ^ 5 - 18142970 * r ^ 4 - 7930580 * r ^ 3 - 2582060 * r ^ 2 - 562445 * r - 66635

private lemma ninthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := ninth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma ninth_gapNumerator_neg_of_le_17_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 17 / 2) :
    ninthNumPoly r < 0 := by
  have hrep :
      -ninthNumPoly r =
        (1 / 827240261886336764177 : ℝ) *
          (8733982720 * (17 / 2 - r) ^ 17 +
            775104430080 * r ^ 1 * (17 / 2 - r) ^ 16 +
            35665833492480 * r ^ 2 * (17 / 2 - r) ^ 15 +
            1086282880450560 * r ^ 3 * (17 / 2 - r) ^ 14 +
            24289812638023680 * r ^ 4 * (17 / 2 - r) ^ 13 +
            427096087194083328 * r ^ 5 * (17 / 2 - r) ^ 12 +
            6313540373270913024 * r ^ 6 * (17 / 2 - r) ^ 11 +
            83422332034093707264 * r ^ 7 * (17 / 2 - r) ^ 10 +
            1011051966461227476480 * r ^ 8 * (17 / 2 - r) ^ 9 +
            10936113114539461528320 * r ^ 9 * (17 / 2 - r) ^ 8 +
            99995603081011423057920 * r ^ 10 * (17 / 2 - r) ^ 7 +
            734794766123952270044160 * r ^ 11 * (17 / 2 - r) ^ 6 +
            4165940446667476452541440 * r ^ 12 * (17 / 2 - r) ^ 5 +
            17495789418422658802506240 * r ^ 13 * (17 / 2 - r) ^ 4 +
            51449793272175684910970880 * r ^ 14 * (17 / 2 - r) ^ 3 +
            95532985768510845878823936 * r ^ 15 * (17 / 2 - r) ^ 2 +
            86468945700925927391897088 * r ^ 16 * (17 / 2 - r) ^ 1 +
            1304093594503763108229888 * r ^ 17) := by
    unfold ninthNumPoly
    ring
  have hc : 0 ≤ (17 / 2 : ℝ) - r := by linarith
  have hpos : 0 < -ninthNumPoly r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    rcases eq_or_lt_of_le hr with h0 | hpos
    · subst r
      norm_num
    · positivity
  linarith

private lemma ninth_gapNumerator_pos_of_ge_35_4 {r : ℝ}
    (hr : 35 / 4 ≤ r) :
    0 < ninthNumPoly r := by
  let s : ℝ := r - 35 / 4
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      ninthNumPoly r =
        (1 / 524288 : ℝ) *
          (7134477701605763718827845 +
            72838241889427992929188940 * s +
            113156178918107590905905920 * s ^ 2 +
            87504383635084005878543360 * s ^ 3 +
            42794678775997916808586240 * s ^ 4 +
            14675365271716374732935168 * s ^ 5 +
            3729650277874349547716608 * s ^ 6 +
            725630204140229805867008 * s ^ 7 +
            110167022229356444385280 * s ^ 8 +
            13185453408156909568000 * s ^ 9 +
            1247922928671694782464 * s ^ 10 +
            93072460562745524224 * s ^ 11 +
            5412073577815998464 * s ^ 12 +
            240523335958528000 * s ^ 13 +
            7897338903265280 * s ^ 14 +
            180663504338944 * s ^ 15 +
            2572685410304 * s ^ 16 +
            17179869184 * s ^ 17) := by
    unfold ninthNumPoly
    dsimp [s]
    ring
  rw [hrep]
  positivity

/-- The ninth derivative is strictly negative throughout `[0, 17/2]`. -/
theorem middleCubicNormalizedGapNinthDeriv_neg_of_le_17_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 17 / 2) :
    middleCubicNormalizedGapNinthDeriv r < 0 := by
  have hnum : ninthNumPoly r < 0 :=
    ninth_gapNumerator_neg_of_le_17_2 hr hrle
  unfold middleCubicNormalizedGapNinthDeriv
  change 945 * ninthNumPoly r /
      (256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (ninthGapDenominator_pos hr)

/-- The ninth derivative is strictly positive throughout `[35/4, ∞)`. -/
theorem middleCubicNormalizedGapNinthDeriv_pos_of_ge_35_4 {r : ℝ}
    (hr : 35 / 4 ≤ r) :
    0 < middleCubicNormalizedGapNinthDeriv r := by
  have hnum : 0 < ninthNumPoly r :=
    ninth_gapNumerator_pos_of_ge_35_4 hr
  unfold middleCubicNormalizedGapNinthDeriv
  change 0 < 945 * ninthNumPoly r /
      (256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (ninthGapDenominator_pos (by linarith))

/-- The eighth derivative is strictly decreasing on `[0, 17/2]`. -/
theorem middleCubicNormalizedGapEighthDeriv_strictAntiOn_Icc_zero_17_2 :
    StrictAntiOn middleCubicNormalizedGapEighthDeriv (Icc 0 (17 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapNinthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapNinthDeriv_neg_of_le_17_2 hx.1.le hx.2.le

/-- The eighth derivative is strictly increasing on `[35/4, ∞)`. -/
theorem middleCubicNormalizedGapEighthDeriv_strictMonoOn_Ici_35_4 :
    StrictMonoOn middleCubicNormalizedGapEighthDeriv (Ici (35 / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapNinthDeriv) ?_ ?_ ?_
  · intro x hx
    change 35 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 35 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 35 / 4 < x at hx
    exact middleCubicNormalizedGapNinthDeriv_pos_of_ge_35_4 hx.le

/-- The seventh derivative is concave on `[0, 17/2]`. -/
theorem middleCubicNormalizedGapSeventhDeriv_concaveOn_Icc_zero_17_2 :
    ConcaveOn ℝ (Icc 0 (17 / 2)) middleCubicNormalizedGapSeventhDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighthDeriv)
    (f'' := middleCubicNormalizedGapNinthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapNinthDeriv_neg_of_le_17_2 hx.1.le hx.2.le).le

/-- The seventh derivative is convex on `[35/4, ∞)`. -/
theorem middleCubicNormalizedGapSeventhDeriv_convexOn_Ici_35_4 :
    ConvexOn ℝ (Ici (35 / 4)) middleCubicNormalizedGapSeventhDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighthDeriv)
    (f'' := middleCubicNormalizedGapNinthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 35 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 35 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 35 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 35 / 4 < x at hx
    exact (middleCubicNormalizedGapNinthDeriv_pos_of_ge_35_4 hx.le).le

private def ninthNumPolyDeriv (r : ℝ) : ℝ :=
  557056 * r ^ 16 + 524288 * r ^ 15 - 17940480 * r ^ 14 - 118415360 * r ^ 13 - 397196800 * r ^ 12 - 871256064 * r ^ 11 - 1359408512 * r ^ 10 - 1576349920 * r ^ 9 - 1402868925 * r ^ 8 - 997818520 * r ^ 7 - 603084188 * r ^ 6 - 331715784 * r ^ 5 - 167914270 * r ^ 4 - 72571880 * r ^ 3 - 23791740 * r ^ 2 - 5164120 * r - 562445

private noncomputable def ninthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C 32768 * Polynomial.X ^ 17 +
    Polynomial.C 32768 * Polynomial.X ^ 16 - Polynomial.C 1196032 * Polynomial.X ^ 15 - Polynomial.C 8458240 * Polynomial.X ^ 14 - Polynomial.C 30553600 * Polynomial.X ^ 13 - Polynomial.C 72604672 * Polynomial.X ^ 12 - Polynomial.C 123582592 * Polynomial.X ^ 11 - Polynomial.C 157634992 * Polynomial.X ^ 10 - Polynomial.C 155874325 * Polynomial.X ^ 9 - Polynomial.C 124727315 * Polynomial.X ^ 8 - Polynomial.C 86154884 * Polynomial.X ^ 7 - Polynomial.C 55285964 * Polynomial.X ^ 6 - Polynomial.C 33582854 * Polynomial.X ^ 5 - Polynomial.C 18142970 * Polynomial.X ^ 4 - Polynomial.C 7930580 * Polynomial.X ^ 3 - Polynomial.C 2582060 * Polynomial.X ^ 2 - Polynomial.C 562445 * Polynomial.X ^ 1 - Polynomial.C 66635

private lemma ninth_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt ninthNumPoly (ninthNumPolyDeriv r) r := by
  have h := ninthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => ninthGapNumPolynomial.eval x) = ninthNumPoly := by
    funext x
    simp [ninthGapNumPolynomial, ninthNumPoly]
  rw [hfun] at h
  convert h using 1
  simp [ninthGapNumPolynomial, ninthNumPolyDeriv]
  ring

private lemma ninth_gapNumeratorDeriv_pos_of_ge_17_2 {r : ℝ}
    (hr : 17 / 2 ≤ r) :
    0 < ninthNumPolyDeriv r := by
  let s : ℝ := r - 17 / 2
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      ninthNumPolyDeriv r =
        (1 / 256 : ℝ) *
          (14774667875542728527571 +
            60046140603038073619824 * s +
            77358012351730091436240 * s ^ 2 +
            53864753547458066316480 * s ^ 3 +
            24275088387861996644640 * s ^ 4 +
            7723437577405085046528 * s ^ 5 +
            1820886839181080708352 * s ^ 6 +
            327264652473790387200 * s ^ 7 +
            45560896962679100160 * s ^ 8 +
            4947529208968028160 * s ^ 9 +
            418756396944162816 * s ^ 10 +
            27386851363651584 * s ^ 11 +
            1358689812480000 * s ^ 12 +
            49485101137920 * s ^ 13 +
            1248916930560 * s ^ 14 +
            19528679424 * s ^ 15 +
            142606336 * s ^ 16) := by
    unfold ninthNumPolyDeriv
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma ninth_gapNumerator_strictMonoOn_Ici_17_2 :
    StrictMonoOn ninthNumPoly (Ici (17 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := ninthNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (ninth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (ninth_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 17 / 2 < x at hx
    exact ninth_gapNumeratorDeriv_pos_of_ge_17_2 hx.le

private lemma ninthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapNinthDeriv r = 0 ↔ ninthNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapNinthDeriv at h
    change 945 * ninthNumPoly r /
      (256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h945 | hN
      · norm_num at h945
      · exact hN
    · exact absurd hden (ninthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapNinthDeriv
    change 945 * ninthNumPoly r /
      (256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The ninth derivative has exactly one zero in `(17/2, 35/4)`. -/
theorem existsUnique_middleCubicNormalizedGapNinthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (17 / 2) (35 / 4) ∧
      middleCubicNormalizedGapNinthDeriv r = 0 := by
  have ha : (17 / 2 : ℝ) ≤ 35 / 4 := by norm_num
  have hcont : ContinuousOn ninthNumPoly (Icc (17 / 2) (35 / 4)) := by
    intro x hx
    exact (ninth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  have hfa : ninthNumPoly (17 / 2) < 0 :=
    ninth_gapNumerator_neg_of_le_17_2 (by norm_num) le_rfl
  have hfb : 0 < ninthNumPoly (35 / 4) :=
    ninth_gapNumerator_pos_of_ge_35_4 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (ninthNumPoly (17 / 2))
      (ninthNumPoly (35 / 4)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxzero : middleCubicNormalizedGapNinthDeriv x = 0 :=
    (ninthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxval
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : ninthNumPoly y = 0 :=
    (ninthDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := ninth_gapNumerator_strictMonoOn_Ici_17_2
  have hxI : x ∈ Ici (17 / 2) := hxmem.1.le
  have hyI : y ∈ Ici (17 / 2) := hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxval, hyN] at h
    exact absurd h (lt_irrefl 0)

private lemma ninth_gapSqrt_nine_fiftysixths :
    Real.sqrt ((9 / 56 : ℝ) ^ 2 + 9 / 56 + 1) = 61 / 56 := by
  rw [show (9 / 56 : ℝ) ^ 2 + 9 / 56 + 1 = (61 / 56) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma ninth_gapSqrt_fiftysix_ninths :
    Real.sqrt ((56 / 9 : ℝ) ^ 2 + 56 / 9 + 1) = 61 / 9 := by
  rw [show (56 / 9 : ℝ) ^ 2 + 56 / 9 + 1 = (61 / 9) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma ninth_gapSqrt_thirtytwo_fortyfifths :
    Real.sqrt ((32 / 45 : ℝ) ^ 2 + 32 / 45 + 1) = 67 / 45 := by
  rw [show (32 / 45 : ℝ) ^ 2 + 32 / 45 + 1 = (67 / 45) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma ninth_gapSqrt_fortyfive_thirtytwos :
    Real.sqrt ((45 / 32 : ℝ) ^ 2 + 45 / 32 + 1) = 67 / 32 := by
  rw [show (45 / 32 : ℝ) ^ 2 + 45 / 32 + 1 = (67 / 32) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact ninth derivative at `0`. -/
theorem middleCubicNormalizedGapNinthDeriv_zero :
    middleCubicNormalizedGapNinthDeriv 0 = -62970075/256 := by
  unfold middleCubicNormalizedGapNinthDeriv
  norm_num

/-- Exact ninth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapNinthDeriv_one :
    middleCubicNormalizedGapNinthDeriv 1 = -30905 * Real.sqrt 3 / 192 := by
  unfold middleCubicNormalizedGapNinthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Exact ninth derivative at the fresh Eisenstein root ratio `9/56`. -/
theorem middleCubicNormalizedGapNinthDeriv_nine_fiftysixths :
    middleCubicNormalizedGapNinthDeriv (9 / 56) =
      -32093963615108755822525924388846871237291708109553664/603629918684187806333801082804814650328572265625 := by
  unfold middleCubicNormalizedGapNinthDeriv
  rw [ninth_gapSqrt_nine_fiftysixths]
  norm_num

/-- Exact ninth derivative at the fresh Eisenstein root ratio `56/9`. -/
theorem middleCubicNormalizedGapNinthDeriv_fiftysix_ninths :
    middleCubicNormalizedGapNinthDeriv (56 / 9) =
      -20292414004453722090464693992392463588326764991/154529259183152078421453077198032550484114500000000 := by
  unfold middleCubicNormalizedGapNinthDeriv
  rw [ninth_gapSqrt_fiftysix_ninths]
  norm_num

/-- Exact ninth derivative at the fresh Eisenstein root ratio `32/45`. -/
theorem middleCubicNormalizedGapNinthDeriv_thirtytwo_fortyfifths :
    middleCubicNormalizedGapNinthDeriv (32 / 45) =
      -3253056686058498787613156648114456885779984123681640625/2960198423072957370838779440836266734798547319753984 := by
  unfold middleCubicNormalizedGapNinthDeriv
  rw [ninth_gapSqrt_thirtytwo_fortyfifths]
  norm_num

/-- Exact ninth derivative at the fresh Eisenstein root ratio `45/32`. -/
theorem middleCubicNormalizedGapNinthDeriv_fortyfive_thirtytwos :
    middleCubicNormalizedGapNinthDeriv (45 / 32) =
      -574775230517104630713602462632790571845008805068800/11563275090128739729838982190766666932806825467789 := by
  unfold middleCubicNormalizedGapNinthDeriv
  rw [ninth_gapSqrt_fortyfive_thirtytwos]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNinthDerivatives

import Trial.Power.OwnReference.MiddleCubicGapRatioTenthDerivatives

/-!
# Eleventh-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap
`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit eleventh derivative

`g^(11)(r) = 51975 * P(r) / (1024 * (1+r)^12 * (r^2+r+1)^10 * sqrt (r^2+r+1))`,

where `P` is the degree-twenty-one polynomial defined below. Exact positivity
certificates show that the eleventh derivative is negative on `[0, 21/2]` and
positive on `[11, infinity)`. Consequently the tenth derivative is strictly
decreasing on the first interval and strictly increasing on the second, with
the corresponding concavity/convexity refinements for the ninth derivative.
The numerator is strictly increasing on `[21/2, infinity)`, so the eleventh
derivative has a unique zero in `(21/2, 11)`. Exact rational values are
recorded at `0`, `11/85`, `85/11`, `161/15`, and `15/161`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEleventhDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNinthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTenthDerivatives

/-- The explicit eleventh derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapEleventhDeriv (r : ℝ) : ℝ :=
  51975 * (262144 * r ^ 21 +
      393216 * r ^ 20 -
      14254080 * r ^ 19 -
      126484480 * r ^ 18 -
      571576320 * r ^ 17 -
      1704351744 * r ^ 16 -
      3651694080 * r ^ 15 -
      5849156736 * r ^ 14 -
      7165120392 * r ^ 13 -
      6880416716 * r ^ 12 -
      5493886329 * r ^ 11 -
      4201138725 * r ^ 10 -
      3610215475 * r ^ 9 -
      3335904315 * r ^ 8 -
      2785546890 * r ^ 7 -
      1896428514 * r ^ 6 -
      1017770814 * r ^ 5 -
      426406482 * r ^ 4 -
      137992589 * r ^ 3 -
      33555657 * r ^ 2 -
      5658999 * r -
      527959) /
    (1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma eleventh_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_eleventh_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_eleventh_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_eleventh_gapRadicand r).sqrt (eleventh_gapRadicand_pos r).ne'

private noncomputable def eleventhTenthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-131072) * Polynomial.X ^ 19 +
    Polynomial.C (-163840) * Polynomial.X ^ 18 +
    Polynomial.C (5898240) * Polynomial.X ^ 17 +
    Polynomial.C (47013888) * Polynomial.X ^ 16 +
    Polynomial.C (191182848) * Polynomial.X ^ 15 +
    Polynomial.C (512414208) * Polynomial.X ^ 14 +
    Polynomial.C (985883136) * Polynomial.X ^ 13 +
    Polynomial.C (1420654944) * Polynomial.X ^ 12 +
    Polynomial.C (1578114036) * Polynomial.X ^ 11 +
    Polynomial.C (1400703469) * Polynomial.X ^ 10 +
    Polynomial.C (1062747026) * Polynomial.X ^ 9 +
    Polynomial.C (768913845) * Polynomial.X ^ 8 +
    Polynomial.C (571168560) * Polynomial.X ^ 7 +
    Polynomial.C (411970266) * Polynomial.X ^ 6 +
    Polynomial.C (257201628) * Polynomial.X ^ 5 +
    Polynomial.C (128436210) * Polynomial.X ^ 4 +
    Polynomial.C (49007532) * Polynomial.X ^ 3 +
    Polynomial.C (13715673) * Polynomial.X ^ 2 +
    Polynomial.C (2592706) * Polynomial.X ^ 1 +
    Polynomial.C (268121)

private lemma eleventh_tenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 4725 * (-131072 * x ^ 19 -
        163840 * x ^ 18 +
        5898240 * x ^ 17 +
        47013888 * x ^ 16 +
        191182848 * x ^ 15 +
        512414208 * x ^ 14 +
        985883136 * x ^ 13 +
        1420654944 * x ^ 12 +
        1578114036 * x ^ 11 +
        1400703469 * x ^ 10 +
        1062747026 * x ^ 9 +
        768913845 * x ^ 8 +
        571168560 * x ^ 7 +
        411970266 * x ^ 6 +
        257201628 * x ^ 5 +
        128436210 * x ^ 4 +
        49007532 * x ^ 3 +
        13715673 * x ^ 2 +
        2592706 * x +
        268121))
      (4725 * (-2490368 * r ^ 18 -
        2949120 * r ^ 17 +
        100270080 * r ^ 16 +
        752222208 * r ^ 15 +
        2867742720 * r ^ 14 +
        7173798912 * r ^ 13 +
        12816480768 * r ^ 12 +
        17047859328 * r ^ 11 +
        17359254396 * r ^ 10 +
        14007034690 * r ^ 9 +
        9564723234 * r ^ 8 +
        6151310760 * r ^ 7 +
        3998179920 * r ^ 6 +
        2471821596 * r ^ 5 +
        1286008140 * r ^ 4 +
        513744840 * r ^ 3 +
        147022596 * r ^ 2 +
        27431346 * r +
        2592706)) r := by
  have h := (eleventhTenthNumPolynomial.hasDerivAt r).const_mul 4725
  have hfun : (fun x : ℝ => 4725 * eleventhTenthNumPolynomial.eval x) =
      (fun x : ℝ => 4725 * (-131072 * x ^ 19 -
        163840 * x ^ 18 +
        5898240 * x ^ 17 +
        47013888 * x ^ 16 +
        191182848 * x ^ 15 +
        512414208 * x ^ 14 +
        985883136 * x ^ 13 +
        1420654944 * x ^ 12 +
        1578114036 * x ^ 11 +
        1400703469 * x ^ 10 +
        1062747026 * x ^ 9 +
        768913845 * x ^ 8 +
        571168560 * x ^ 7 +
        411970266 * x ^ 6 +
        257201628 * x ^ 5 +
        128436210 * x ^ 4 +
        49007532 * x ^ 3 +
        13715673 * x ^ 2 +
        2592706 * x +
        268121)) := by
    funext x
    simp [eleventhTenthNumPolynomial] ; ring
  rw [hfun] at h
  convert h using 1
  simp [eleventhTenthNumPolynomial]
  ring

private lemma eleventh_tenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 512 * (1 + x) ^ 11 * (x ^ 2 + x + 1) ^ 9 *
        Real.sqrt (x ^ 2 + x + 1))
      (512 * ((11 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 9 +
          (1 + r) ^ 11 * (9 * (r ^ 2 + r + 1) ^ 8 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        512 * ((1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow11 : HasDerivAt (fun x : ℝ => (1 + x) ^ 11) (11 * (1 + r) ^ 10) r := by
    convert hone.pow 11 using 1
    norm_num
  have hQ := hasDerivAt_eleventh_gapRadicand r
  have hQ9 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 9)
      (9 * (r ^ 2 + r + 1) ^ 8 * (2 * r + 1)) r := by
    convert hQ.pow 9 using 1
  have hsqrt := hasDerivAt_eleventh_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 11 * (x ^ 2 + x + 1) ^ 9)
      (11 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 9 +
        (1 + r) ^ 11 * (9 * (r ^ 2 + r + 1) ^ 8 * (2 * r + 1))) r :=
    hpow11.mul hQ9
  have h := (hprod.const_mul 512).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit tenth-derivative function has the stated eleventh derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapTenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapTenthDeriv
      (middleCubicNormalizedGapEleventhDeriv r) r := by
  have hN := eleventh_tenthNumerator_hasDerivAt r
  have hD := eleventh_tenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (eleventh_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapTenthDeriv middleCubicNormalizedGapEleventhDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (eleventh_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit tenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapTenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapTenthDeriv r =
      middleCubicNormalizedGapEleventhDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapTenthDeriv hr).deriv

/-- The genuine eleventh derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))
      (middleCubicNormalizedGapEleventhDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapTenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The eleventh derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))) r =
      middleCubicNormalizedGapEleventhDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private def eleventhNumPoly (r : ℝ) : ℝ :=
  262144 * r ^ 21 +
    393216 * r ^ 20 -
    14254080 * r ^ 19 -
    126484480 * r ^ 18 -
    571576320 * r ^ 17 -
    1704351744 * r ^ 16 -
    3651694080 * r ^ 15 -
    5849156736 * r ^ 14 -
    7165120392 * r ^ 13 -
    6880416716 * r ^ 12 -
    5493886329 * r ^ 11 -
    4201138725 * r ^ 10 -
    3610215475 * r ^ 9 -
    3335904315 * r ^ 8 -
    2785546890 * r ^ 7 -
    1896428514 * r ^ 6 -
    1017770814 * r ^ 5 -
    426406482 * r ^ 4 -
    137992589 * r ^ 3 -
    33555657 * r ^ 2 -
    5658999 * r -
    527959

private lemma eleventhGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := eleventh_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma eleventh_gapNumerator_neg_of_le_21_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 21 / 2) :
    eleventhNumPoly r < 0 := by
  have hrep :
      -eleventhNumPoly r =
        (1 / 5842587018385982521381124421 : ℝ) *
          (1107210272768 * (21 / 2 - r) ^ 21 +
          147863116972032 * r ^ 1 * (21 / 2 - r) ^ 20 +
          10483185461231616 * r ^ 2 * (21 / 2 - r) ^ 19 +
          507565879993303040 * r ^ 3 * (21 / 2 - r) ^ 18 +
          18375031871309611008 * r ^ 4 * (21 / 2 - r) ^ 17 +
          516594404491552751616 * r ^ 5 * (21 / 2 - r) ^ 16 +
          11471972289250078556160 * r ^ 6 * (21 / 2 - r) ^ 15 +
          203345221644225678901248 * r ^ 7 * (21 / 2 - r) ^ 14 +
          2925524753439511639449600 * r ^ 8 * (21 / 2 - r) ^ 13 +
          35657114956325464589553664 * r ^ 9 * (21 / 2 - r) ^ 12 +
          403609890575980892642764800 * r ^ 10 * (21 / 2 - r) ^ 11 +
          4720710261772527763368520704 * r ^ 11 * (21 / 2 - r) ^ 10 +
          57029453704573290905188833280 * r ^ 12 * (21 / 2 - r) ^ 9 +
          636344760129980975311703915520 * r ^ 13 * (21 / 2 - r) ^ 8 +
          5923538680460763699325973975040 * r ^ 14 * (21 / 2 - r) ^ 7 +
          43524985603454857314076252821504 * r ^ 15 * (21 / 2 - r) ^ 6 +
          244255349774597068985183355949056 * r ^ 16 * (21 / 2 - r) ^ 5 +
          1012233698386719377024113400752128 * r ^ 17 * (21 / 2 - r) ^ 4 +
          2939281984796058041939078283315200 * r ^ 18 * (21 / 2 - r) ^ 3 +
          5397940345109564863894241558068224 * r ^ 19 * (21 / 2 - r) ^ 2 +
          4811198700383319915246986403624960 * r ^ 20 * (21 / 2 - r) ^ 1 +
          14777747856162916478932851805184 * r ^ 21) := by
    unfold eleventhNumPoly
    ring
  have hc : 0 ≤ (21 / 2 : ℝ) - r := by linarith
  have hpos : 0 < -eleventhNumPoly r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  linarith

private lemma eleventh_gapNumerator_pos_of_ge_11 {r : ℝ}
    (hr : 11 ≤ r) :
    0 < eleventhNumPoly r := by
  let s : ℝ := r - 11
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      eleventhNumPoly r =
        244495422928067376941891584 +
        943597485439114733492109312 * s ^ 1 +
        1243521658753210527690326016 * s ^ 2 +
        912815291714591820460490752 * s ^ 3 +
        444499832376376124544479232 * s ^ 4 +
        156685423750776306476181504 * s ^ 5 +
        42069119749781423165603328 * s ^ 6 +
        8885576002064321876961024 * s ^ 7 +
        1508132285114145802124688 * s ^ 8 +
        208618539276483044132888 * s ^ 9 +
        23730998970806592435330 * s ^ 10 +
        2230778621481746763111 * s ^ 11 +
        173529077037948605372 * s ^ 12 +
        11147796971715427704 * s ^ 13 +
        588107435427057024 * s ^ 14 +
        25226276389556736 * s ^ 15 +
        866164133394432 * s ^ 16 +
        23246826762240 * s ^ 17 +
        469989621760 * s ^ 18 +
        6733332480 * s ^ 19 +
        60948480 * s ^ 20 +
        262144 * s ^ 21 := by
    unfold eleventhNumPoly
    dsimp [s]
    ring
  have hpos : 0 < eleventhNumPoly r := by
    rw [hrep]
    positivity
  exact hpos

/-- The eleventh derivative is strictly negative throughout `[0, 21/2]`. -/
theorem middleCubicNormalizedGapEleventhDeriv_neg_of_le_21_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 21 / 2) :
    middleCubicNormalizedGapEleventhDeriv r < 0 := by
  have hnum : eleventhNumPoly r < 0 :=
    eleventh_gapNumerator_neg_of_le_21_2 hr hrle
  unfold middleCubicNormalizedGapEleventhDeriv
  change 51975 * eleventhNumPoly r /
      (1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (eleventhGapDenominator_pos hr)

/-- The eleventh derivative is strictly positive throughout `[11, infinity)`. -/
theorem middleCubicNormalizedGapEleventhDeriv_pos_of_ge_11 {r : ℝ}
    (hr : 11 ≤ r) :
    0 < middleCubicNormalizedGapEleventhDeriv r := by
  have hnum : 0 < eleventhNumPoly r :=
    eleventh_gapNumerator_pos_of_ge_11 hr
  unfold middleCubicNormalizedGapEleventhDeriv
  change 0 < 51975 * eleventhNumPoly r /
      (1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (eleventhGapDenominator_pos (by linarith))

/-- The tenth derivative is strictly decreasing on `[0, 21/2]`. -/
theorem middleCubicNormalizedGapTenthDeriv_strictAntiOn_Icc_zero_21_2 :
    StrictAntiOn middleCubicNormalizedGapTenthDeriv (Icc 0 (21 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEleventhDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapEleventhDeriv_neg_of_le_21_2 hx.1.le hx.2.le

/-- The tenth derivative is strictly increasing on `[11, infinity)`. -/
theorem middleCubicNormalizedGapTenthDeriv_strictMonoOn_Ici_11 :
    StrictMonoOn middleCubicNormalizedGapTenthDeriv (Ici (11 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapEleventhDeriv) ?_ ?_ ?_
  · intro x hx
    change (11 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (11 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (11 : ℝ) < x at hx
    exact middleCubicNormalizedGapEleventhDeriv_pos_of_ge_11 (by linarith)

/-- The ninth derivative is concave on `[0, 21/2]`. -/
theorem middleCubicNormalizedGapNinthDeriv_concaveOn_Icc_zero_21_2 :
    ConcaveOn ℝ (Icc 0 (21 / 2)) middleCubicNormalizedGapNinthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapTenthDeriv)
    (f'' := middleCubicNormalizedGapEleventhDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapEleventhDeriv_neg_of_le_21_2 hx.1.le hx.2.le).le

/-- The ninth derivative is convex on `[11, infinity)`. -/
theorem middleCubicNormalizedGapNinthDeriv_convexOn_Ici_11 :
    ConvexOn ℝ (Ici (11 : ℝ)) middleCubicNormalizedGapNinthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapTenthDeriv)
    (f'' := middleCubicNormalizedGapEleventhDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (11 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (11 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (11 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (11 : ℝ) < x at hx
    exact (middleCubicNormalizedGapEleventhDeriv_pos_of_ge_11 hx.le).le

private def eleventhNumPolyDeriv (r : ℝ) : ℝ :=
  5505024 * r ^ 20 +
    7864320 * r ^ 19 -
    270827520 * r ^ 18 -
    2276720640 * r ^ 17 -
    9716797440 * r ^ 16 -
    27269627904 * r ^ 15 -
    54775411200 * r ^ 14 -
    81888194304 * r ^ 13 -
    93146565096 * r ^ 12 -
    82565000592 * r ^ 11 -
    60432749619 * r ^ 10 -
    42011387250 * r ^ 9 -
    32491939275 * r ^ 8 -
    26687234520 * r ^ 7 -
    19498828230 * r ^ 6 -
    11378571084 * r ^ 5 -
    5088854070 * r ^ 4 -
    1705625928 * r ^ 3 -
    413977767 * r ^ 2 -
    67111314 * r -
    5658999

private noncomputable def eleventhGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (262144) * Polynomial.X ^ 21 +
    Polynomial.C (393216) * Polynomial.X ^ 20 +
    Polynomial.C (-14254080) * Polynomial.X ^ 19 +
    Polynomial.C (-126484480) * Polynomial.X ^ 18 +
    Polynomial.C (-571576320) * Polynomial.X ^ 17 +
    Polynomial.C (-1704351744) * Polynomial.X ^ 16 +
    Polynomial.C (-3651694080) * Polynomial.X ^ 15 +
    Polynomial.C (-5849156736) * Polynomial.X ^ 14 +
    Polynomial.C (-7165120392) * Polynomial.X ^ 13 +
    Polynomial.C (-6880416716) * Polynomial.X ^ 12 +
    Polynomial.C (-5493886329) * Polynomial.X ^ 11 +
    Polynomial.C (-4201138725) * Polynomial.X ^ 10 +
    Polynomial.C (-3610215475) * Polynomial.X ^ 9 +
    Polynomial.C (-3335904315) * Polynomial.X ^ 8 +
    Polynomial.C (-2785546890) * Polynomial.X ^ 7 +
    Polynomial.C (-1896428514) * Polynomial.X ^ 6 +
    Polynomial.C (-1017770814) * Polynomial.X ^ 5 +
    Polynomial.C (-426406482) * Polynomial.X ^ 4 +
    Polynomial.C (-137992589) * Polynomial.X ^ 3 +
    Polynomial.C (-33555657) * Polynomial.X ^ 2 +
    Polynomial.C (-5658999) * Polynomial.X ^ 1 +
    Polynomial.C (-527959)

private lemma eleventh_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt eleventhNumPoly (eleventhNumPolyDeriv r) r := by
  have h := eleventhGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => eleventhGapNumPolynomial.eval x) = eleventhNumPoly := by
    funext x
    simp [eleventhGapNumPolynomial, eleventhNumPoly] ; ring
  rw [hfun] at h
  convert h using 1
  simp [eleventhGapNumPolynomial, eleventhNumPolyDeriv]
  ring

private lemma eleventh_gapNumeratorDeriv_pos_of_ge_21_2 {r : ℝ}
    (hr : 21 / 2 ≤ r) :
    0 < eleventhNumPolyDeriv r := by
  let s : ℝ := r - 21 / 2
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      eleventhNumPolyDeriv r =
        (1 / 1024 : ℝ) *
          (209303664220791418768108096899 +
          777022273709986367811699153516 * s ^ 1 +
          1005795174132258805332714827892 * s ^ 2 +
          727122562829411417745678782784 * s ^ 3 +
          348372405426018837608489655360 * s ^ 4 +
          120530903690081352924853863552 * s ^ 5 +
          31658528862878294057485908096 * s ^ 6 +
          6514764697091671719573537792 * s ^ 7 +
          1072078590677886793744429824 * s ^ 8 +
          142960062985748451318328320 * s ^ 9 +
          15569839466794524664169472 * s ^ 10 +
          1389862022292393920495616 * s ^ 11 +
          101649608428925817741312 * s ^ 12 +
          6064225222403568697344 * s ^ 13 +
          292470041601300234240 * s ^ 14 +
          11235261207571070976 * s ^ 15 +
          335907954182062080 * s ^ 16 +
          7536373577809920 * s ^ 17 +
          119413344829440 * s ^ 18 +
          1191853424640 * s ^ 19 +
          5637144576 * s ^ 20) := by
    unfold eleventhNumPolyDeriv
    dsimp [s]
    ring
  have hpos : 0 < eleventhNumPolyDeriv r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    positivity
  exact hpos

private lemma eleventh_gapNumerator_strictMonoOn_Ici_21_2 :
    StrictMonoOn eleventhNumPoly (Ici (21 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := eleventhNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (eleventh_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (eleventh_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 21 / 2 < x at hx
    exact eleventh_gapNumeratorDeriv_pos_of_ge_21_2 hx.le

private lemma eleventhDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapEleventhDeriv r = 0 ↔ eleventhNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapEleventhDeriv at h
    change 51975 * eleventhNumPoly r /
      (1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h51975 | hN
      · norm_num at h51975
      · exact hN
    · exact absurd hden (eleventhGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapEleventhDeriv
    change 51975 * eleventhNumPoly r /
      (1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The eleventh derivative has exactly one zero in `(21/2, 11)`. -/
theorem existsUnique_middleCubicNormalizedGapEleventhDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (21 / 2) (11 : ℝ) ∧
      middleCubicNormalizedGapEleventhDeriv r = 0 := by
  have ha : (21 / 2 : ℝ) ≤ 11 := by norm_num
  have hcont : ContinuousOn eleventhNumPoly (Icc (21 / 2) 11) := by
    intro x hx
    exact (eleventh_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  have hfa : eleventhNumPoly (21 / 2) < 0 :=
    eleventh_gapNumerator_neg_of_le_21_2 (r := (21 / 2 : ℝ)) (by norm_num) le_rfl
  have hfb : 0 < eleventhNumPoly 11 :=
    eleventh_gapNumerator_pos_of_ge_11 (r := (11 : ℝ)) le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (eleventhNumPoly (21 / 2)) (eleventhNumPoly 11) :=
    ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : eleventhNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapEleventhDeriv x = 0 :=
    (eleventhDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : eleventhNumPoly y = 0 :=
    (eleventhDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := eleventh_gapNumerator_strictMonoOn_Ici_21_2
  have hxI : x ∈ Ici (21 / 2) := hxmem.1.le
  have hyI : y ∈ Ici (21 / 2) := hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

private lemma eleventh_gapSqrt_eleven_eightyfifths :
    Real.sqrt ((11 / 85 : ℝ) ^ 2 + 11 / 85 + 1) = 91 / 85 := by
  rw [show (11 / 85 : ℝ) ^ 2 + 11 / 85 + 1 = (91 / 85) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eleventh_gapSqrt_eightyfive_elevenths :
    Real.sqrt ((85 / 11 : ℝ) ^ 2 + 85 / 11 + 1) = 91 / 11 := by
  rw [show (85 / 11 : ℝ) ^ 2 + 85 / 11 + 1 = (91 / 11) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eleventh_gapSqrt_onehundredsixtyone_fifteenths :
    Real.sqrt ((161 / 15 : ℝ) ^ 2 + 161 / 15 + 1) = 169 / 15 := by
  rw [show (161 / 15 : ℝ) ^ 2 + 161 / 15 + 1 = (169 / 15) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma eleventh_gapSqrt_fifteen_onehundredsixtyfirsts :
    Real.sqrt ((15 / 161 : ℝ) ^ 2 + 15 / 161 + 1) = 169 / 161 := by
  rw [show (15 / 161 : ℝ) ^ 2 + 15 / 161 + 1 = (169 / 161) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eleventh derivative at `0`. -/
theorem middleCubicNormalizedGapEleventhDeriv_zero :
    middleCubicNormalizedGapEleventhDeriv 0 = -27440669025 / 1024 := by
  unfold middleCubicNormalizedGapEleventhDeriv
  norm_num

/-- Exact eleventh derivative at the fresh Eisenstein root ratio `11/85`. -/
theorem middleCubicNormalizedGapEleventhDeriv_eleven_eightyfifths :
    middleCubicNormalizedGapEleventhDeriv (11 / 85) =
      -432762540703794835057282120077554450188708871372406673455810546875/67212324851900243450848073727713336858719382764897733443584 := by
  unfold middleCubicNormalizedGapEleventhDeriv
  rw [eleventh_gapSqrt_eleven_eightyfifths]
  norm_num

/-- Exact eleventh derivative at the fresh Eisenstein root ratio `85/11`. -/
theorem middleCubicNormalizedGapEleventhDeriv_eightyfive_elevenths :
    middleCubicNormalizedGapEleventhDeriv (85 / 11) =
      -1849571676532784957837582875000564012503632244431011525/67212324851900243450848073727713336858719382764897733443584 := by
  unfold middleCubicNormalizedGapEleventhDeriv
  rw [eleventh_gapSqrt_eightyfive_elevenths]
  norm_num

/-- Exact eleventh derivative at the fresh Eisenstein root ratio `161/15`. -/
theorem middleCubicNormalizedGapEleventhDeriv_onehundredsixtyone_fifteenths :
    middleCubicNormalizedGapEleventhDeriv (161 / 15) =
      29627754426183370237149486603740332431534782507165093994140625/736489928455852152635834249743948982775280635347314944351433375350784 := by
  unfold middleCubicNormalizedGapEleventhDeriv
  rw [eleventh_gapSqrt_onehundredsixtyone_fifteenths]
  norm_num

/-- Exact eleventh derivative at the fresh Eisenstein root ratio `15/161`. -/
theorem middleCubicNormalizedGapEleventhDeriv_fifteen_onehundredsixtyfirsts :
    middleCubicNormalizedGapEleventhDeriv (15 / 161) =
      -6948264082936437621562443134875416600946390863689316834108334177293596190225/736489928455852152635834249743948982775280635347314944351433375350784 := by
  unfold middleCubicNormalizedGapEleventhDeriv
  rw [eleventh_gapSqrt_fifteen_onehundredsixtyfirsts]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEleventhDerivatives

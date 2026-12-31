import Trial.Power.OwnReference.MiddleCubicGapRatioEleventhDerivatives

/-!
# Twelfth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit twelfth derivative

`g^(12)(r) = 155925 * P(r) / (2048 * (1+r)^13 * (r^2+r+1)^11 * sqrt (r^2+r+1))`,

where `P` is the primitive degree-twenty-three polynomial below. Shifted
polynomial certificates show that the derivative is positive on `[0, 11]` and
negative on `[12, infinity)`. Consequently the eleventh derivative is strictly
increasing on the first interval and strictly decreasing on the second, with
convexity/concavity refinements for the tenth derivative. The numerator is
strictly decreasing on `[11, infinity)`, so the twelfth derivative has a unique
zero in `(11, 12)`. Exact values are recorded at zero and at the fresh
Eisenstein root ratios `55/57`, `57/55`, `65/88`, and `88/65`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTwelfthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEleventhDerivatives

/-- The explicit twelfth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapTwelfthDeriv (r : ℝ) : ℝ :=
  155925 * (-2097152 * r ^ 23
    - 3670016 * r ^ 22
    + 135528448 * r ^ 21
    + 1325367296 * r ^ 20
    + 6587187200 * r ^ 19
    + 21617057792 * r ^ 18
    + 50987126784 * r ^ 17
    + 89682472704 * r ^ 16
    + 119538002496 * r ^ 15
    + 121955056432 * r ^ 14
    + 98711673016 * r ^ 13
    + 74185037719 * r ^ 12
    + 70369249340 * r ^ 11
    + 83685466454 * r ^ 10
    + 92264113460 * r ^ 9
    + 81712427937 * r ^ 8
    + 56816663352 * r ^ 7
    + 31249854276 * r ^ 6
    + 13747181248 * r ^ 5
    + 4872658249 * r ^ 4
    + 1385192140 * r ^ 3
    + 306048662 * r ^ 2
    + 47909588 * r
    + 4146719) /
    (2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma twelfth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_twelfth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_twelfth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_twelfth_gapRadicand r).sqrt (twelfth_gapRadicand_pos r).ne'

private noncomputable def twelfthEleventhNumPolynomial : Polynomial ℝ :=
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
    Polynomial.C (-527959) * Polynomial.X ^ 0

private lemma twelfth_eleventhNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 51975 * (262144 * x ^ 21
    + 393216 * x ^ 20
    - 14254080 * x ^ 19
    - 126484480 * x ^ 18
    - 571576320 * x ^ 17
    - 1704351744 * x ^ 16
    - 3651694080 * x ^ 15
    - 5849156736 * x ^ 14
    - 7165120392 * x ^ 13
    - 6880416716 * x ^ 12
    - 5493886329 * x ^ 11
    - 4201138725 * x ^ 10
    - 3610215475 * x ^ 9
    - 3335904315 * x ^ 8
    - 2785546890 * x ^ 7
    - 1896428514 * x ^ 6
    - 1017770814 * x ^ 5
    - 426406482 * x ^ 4
    - 137992589 * x ^ 3
    - 33555657 * x ^ 2
    - 5658999 * x
    - 527959))
      (51975 * (5505024 * r ^ 20
    + 7864320 * r ^ 19
    - 270827520 * r ^ 18
    - 2276720640 * r ^ 17
    - 9716797440 * r ^ 16
    - 27269627904 * r ^ 15
    - 54775411200 * r ^ 14
    - 81888194304 * r ^ 13
    - 93146565096 * r ^ 12
    - 82565000592 * r ^ 11
    - 60432749619 * r ^ 10
    - 42011387250 * r ^ 9
    - 32491939275 * r ^ 8
    - 26687234520 * r ^ 7
    - 19498828230 * r ^ 6
    - 11378571084 * r ^ 5
    - 5088854070 * r ^ 4
    - 1705625928 * r ^ 3
    - 413977767 * r ^ 2
    - 67111314 * r
    - 5658999)) r := by
  have h := (twelfthEleventhNumPolynomial.hasDerivAt r).const_mul 51975
  have hfun : (fun x : ℝ => 51975 * twelfthEleventhNumPolynomial.eval x) =
      (fun x : ℝ => 51975 * (262144 * x ^ 21
    + 393216 * x ^ 20
    - 14254080 * x ^ 19
    - 126484480 * x ^ 18
    - 571576320 * x ^ 17
    - 1704351744 * x ^ 16
    - 3651694080 * x ^ 15
    - 5849156736 * x ^ 14
    - 7165120392 * x ^ 13
    - 6880416716 * x ^ 12
    - 5493886329 * x ^ 11
    - 4201138725 * x ^ 10
    - 3610215475 * x ^ 9
    - 3335904315 * x ^ 8
    - 2785546890 * x ^ 7
    - 1896428514 * x ^ 6
    - 1017770814 * x ^ 5
    - 426406482 * x ^ 4
    - 137992589 * x ^ 3
    - 33555657 * x ^ 2
    - 5658999 * x
    - 527959)) := by
    funext x
    simp [twelfthEleventhNumPolynomial] ; ring
  rw [hfun] at h
  convert h using 1
  simp [twelfthEleventhNumPolynomial]
  ring

private lemma twelfth_eleventhDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 1024 * (1 + x) ^ 12 * (x ^ 2 + x + 1) ^ 10 *
        Real.sqrt (x ^ 2 + x + 1))
      (1024 * ((12 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 10 +
          (1 + r) ^ 12 * (10 * (r ^ 2 + r + 1) ^ 9 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        1024 * ((1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow12 : HasDerivAt (fun x : ℝ => (1 + x) ^ 12)
      (12 * (1 + r) ^ 11) r := by
    convert hone.pow 12 using 1
    norm_num
  have hQ := hasDerivAt_twelfth_gapRadicand r
  have hQ10 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 10)
      (10 * (r ^ 2 + r + 1) ^ 9 * (2 * r + 1)) r := by
    convert hQ.pow 10 using 1
  have hsqrt := hasDerivAt_twelfth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 12 * (x ^ 2 + x + 1) ^ 10)
      (12 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 10 +
        (1 + r) ^ 12 * (10 * (r ^ 2 + r + 1) ^ 9 * (2 * r + 1))) r :=
    hpow12.mul hQ10
  have h := (hprod.const_mul 1024).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit eleventh-derivative function has the stated twelfth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapEleventhDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapEleventhDeriv
      (middleCubicNormalizedGapTwelfthDeriv r) r := by
  have hN := twelfth_eleventhNumerator_hasDerivAt r
  have hD := twelfth_eleventhDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (twelfth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      1024 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 10 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapEleventhDeriv middleCubicNormalizedGapTwelfthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (twelfth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit eleventh-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapEleventhDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapEleventhDeriv r =
      middleCubicNormalizedGapTwelfthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hr).deriv

/-- The genuine twelfth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_twelfth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))
      (middleCubicNormalizedGapTwelfthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The iterated twelfth derivative equals the explicit closed form. -/
theorem deriv_twelfth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))) r = middleCubicNormalizedGapTwelfthDeriv r :=
  (hasDerivAt_twelfth_middleCubicNormalizedGapOfRatio hr).deriv


private def twelfthNumPoly (r : ℝ) : ℝ :=
  -2097152 * r ^ 23
    - 3670016 * r ^ 22
    + 135528448 * r ^ 21
    + 1325367296 * r ^ 20
    + 6587187200 * r ^ 19
    + 21617057792 * r ^ 18
    + 50987126784 * r ^ 17
    + 89682472704 * r ^ 16
    + 119538002496 * r ^ 15
    + 121955056432 * r ^ 14
    + 98711673016 * r ^ 13
    + 74185037719 * r ^ 12
    + 70369249340 * r ^ 11
    + 83685466454 * r ^ 10
    + 92264113460 * r ^ 9
    + 81712427937 * r ^ 8
    + 56816663352 * r ^ 7
    + 31249854276 * r ^ 6
    + 13747181248 * r ^ 5
    + 4872658249 * r ^ 4
    + 1385192140 * r ^ 3
    + 306048662 * r ^ 2
    + 47909588 * r
    + 4146719

private lemma twelfthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := twelfth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma twelfth_gapNumerator_pos_of_le_11 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 11) :
    0 < twelfthNumPoly r := by
  have hrep :
      twelfthNumPoly r =
        (1 / 895430243255237372246531 : ℝ) *
          (4146719 * (11 - r) ^ 23
          +           622380005 * r * (11 - r) ^ 22
          +           49675128305 * r ^ 2 * (11 - r) ^ 21
          +           2750442490939 * r ^ 3 * (11 - r) ^ 20
          +           116839408309294 * r ^ 4 * (11 - r) ^ 19
          +           3973016715626530 * r ^ 5 * (11 - r) ^ 18
          +           109749955104406914 * r ^ 6 * (11 - r) ^ 17
          +           2465930624600777334 * r ^ 7 * (11 - r) ^ 16
          +           44873844208324349163 * r ^ 8 * (11 - r) ^ 15
          +           658480061872114579097 * r ^ 9 * (11 - r) ^ 14
          +           7828343088457055150525 * r ^ 10 * (11 - r) ^ 13
          +           78464480661330957235679 * r ^ 11 * (11 - r) ^ 12
          +           751752350447067109912408 * r ^ 12 * (11 - r) ^ 11
          +           8195162235342663502099024 * r ^ 13 * (11 - r) ^ 10
          +           99701984441664238726041664 * r ^ 14 * (11 - r) ^ 9
          +           1121431872636906756018360960 * r ^ 15 * (11 - r) ^ 8
          +           10289117896950500861501614080 * r ^ 16 * (11 - r) ^ 7
          +           73335477754071284033845972992 * r ^ 17 * (11 - r) ^ 6
          +           396139313135221759019384619008 * r ^ 18 * (11 - r) ^ 5
          +           1576205371908167278346989961216 * r ^ 19 * (11 - r) ^ 4
          +           4396959468999563387003423424512 * r ^ 20 * (11 - r) ^ 3
          +           7785880125732472158764918112256 * r ^ 21 * (11 - r) ^ 2
          +           6782395082831094823260264595456 * r ^ 22 * (11 - r)
          +           271479437414728215117697122304 * r ^ 23) := by
    unfold twelfthNumPoly
    ring
  have hc : 0 ≤ (11 : ℝ) - r := by linarith
  have hpos : 0 < twelfthNumPoly r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  exact hpos

private lemma twelfth_gapNumerator_neg_of_ge_12 {r : ℝ}
    (hr : 12 ≤ r) :
    twelfthNumPoly r < 0 := by
  let s : ℝ := r - 12
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -twelfthNumPoly r =
        (  1791308940799012208014585678225
          + 6582832665157028537638401166300 * s
          + 8629885290097652300454869351002 * s ^ 2
          + 6391078556218638800271711046532 * s ^ 3
          + 3167883892289354536971137764343 * s ^ 4
          + 1145386116436438198935703037600 * s ^ 5
          + 317828285495470594657048158876 * s ^ 6
          + 69934154325257102028319815528 * s ^ 7
          + 12474480805549674611326097295 * s ^ 8
          + 1831410545072824229783349052 * s ^ 9
          + 223602365233832086745439706 * s ^ 10
          + 22856166108600034681010644 * s ^ 11
          + 1963246312481965507813193 * s ^ 12
          + 141854358480581112048584 * s ^ 13
          + 8608726349242505056208 * s ^ 14
          + 436927443578019354048 * s ^ 15
          + 18408998929880207616 * s ^ 16
          + 636587529013506048 * s ^ 17
          + 17766764251439104 * s ^ 18
          + 390416643358720 * s ^ 19
          + 6504489975808 * s ^ 20
          + 77236797440 * s ^ 21
          + 582483968 * s ^ 22
          + 2097152 * s ^ 23) := by
    unfold twelfthNumPoly
    dsimp [s]
    ring
  have hpos : 0 < -twelfthNumPoly r := by
    rw [hrep]
    positivity
  linarith

/-- The twelfth derivative is strictly positive throughout `[0, 11]`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_pos_of_le_11 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 11) :
    0 < middleCubicNormalizedGapTwelfthDeriv r := by
  have hnum : 0 < twelfthNumPoly r :=
    twelfth_gapNumerator_pos_of_le_11 hr hrle
  unfold middleCubicNormalizedGapTwelfthDeriv
  change 0 < 155925 * twelfthNumPoly r /
      (2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (twelfthGapDenominator_pos hr)

/-- The twelfth derivative is strictly negative throughout `[12, infinity)`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_neg_of_ge_12 {r : ℝ}
    (hr : 12 ≤ r) :
    middleCubicNormalizedGapTwelfthDeriv r < 0 := by
  have hnum : twelfthNumPoly r < 0 :=
    twelfth_gapNumerator_neg_of_ge_12 hr
  unfold middleCubicNormalizedGapTwelfthDeriv
  change 155925 * twelfthNumPoly r /
      (2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (twelfthGapDenominator_pos (by linarith))

/-- The eleventh derivative is strictly increasing on `[0, 11]`. -/
theorem middleCubicNormalizedGapEleventhDeriv_strictMonoOn_Icc_zero_11 :
    StrictMonoOn middleCubicNormalizedGapEleventhDeriv (Icc 0 11) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapTwelfthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapTwelfthDeriv_pos_of_le_11 hx.1.le hx.2.le

/-- The eleventh derivative is strictly decreasing on `[12, infinity)`. -/
theorem middleCubicNormalizedGapEleventhDeriv_strictAntiOn_Ici_12 :
    StrictAntiOn middleCubicNormalizedGapEleventhDeriv (Ici (12 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapTwelfthDeriv) ?_ ?_ ?_
  · intro x hx
    change (12 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (12 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (12 : ℝ) < x at hx
    exact middleCubicNormalizedGapTwelfthDeriv_neg_of_ge_12 (by linarith)

/-- The tenth derivative is convex on `[0, 11]`. -/
theorem middleCubicNormalizedGapTenthDeriv_convexOn_Icc_zero_11 :
    ConvexOn ℝ (Icc 0 11) middleCubicNormalizedGapTenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEleventhDeriv)
    (f'' := middleCubicNormalizedGapTwelfthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapTwelfthDeriv_pos_of_le_11 hx.1.le hx.2.le).le

/-- The tenth derivative is concave on `[12, infinity)`. -/
theorem middleCubicNormalizedGapTenthDeriv_concaveOn_Ici_12 :
    ConcaveOn ℝ (Ici (12 : ℝ)) middleCubicNormalizedGapTenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapEleventhDeriv)
    (f'' := middleCubicNormalizedGapTwelfthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (12 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (12 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTenthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (12 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (12 : ℝ) < x at hx
    exact (middleCubicNormalizedGapTwelfthDeriv_neg_of_ge_12 hx.le).le


private def twelfthNumPolyDeriv (r : ℝ) : ℝ :=
  -48234496 * r ^ 22
    - 80740352 * r ^ 21
    + 2846097408 * r ^ 20
    + 26507345920 * r ^ 19
    + 125156556800 * r ^ 18
    + 389107040256 * r ^ 17
    + 866781155328 * r ^ 16
    + 1434919563264 * r ^ 15
    + 1793070037440 * r ^ 14
    + 1707370790048 * r ^ 13
    + 1283251749208 * r ^ 12
    + 890220452628 * r ^ 11
    + 774061742740 * r ^ 10
    + 836854664540 * r ^ 9
    + 830377021140 * r ^ 8
    + 653699423496 * r ^ 7
    + 397716643464 * r ^ 6
    + 187499125656 * r ^ 5
    + 68735906240 * r ^ 4
    + 19490632996 * r ^ 3
    + 4155576420 * r ^ 2
    + 612097324 * r
    + 47909588

private noncomputable def twelfthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-2097152) * Polynomial.X ^ 23 +
    Polynomial.C (-3670016) * Polynomial.X ^ 22 +
    Polynomial.C (135528448) * Polynomial.X ^ 21 +
    Polynomial.C (1325367296) * Polynomial.X ^ 20 +
    Polynomial.C (6587187200) * Polynomial.X ^ 19 +
    Polynomial.C (21617057792) * Polynomial.X ^ 18 +
    Polynomial.C (50987126784) * Polynomial.X ^ 17 +
    Polynomial.C (89682472704) * Polynomial.X ^ 16 +
    Polynomial.C (119538002496) * Polynomial.X ^ 15 +
    Polynomial.C (121955056432) * Polynomial.X ^ 14 +
    Polynomial.C (98711673016) * Polynomial.X ^ 13 +
    Polynomial.C (74185037719) * Polynomial.X ^ 12 +
    Polynomial.C (70369249340) * Polynomial.X ^ 11 +
    Polynomial.C (83685466454) * Polynomial.X ^ 10 +
    Polynomial.C (92264113460) * Polynomial.X ^ 9 +
    Polynomial.C (81712427937) * Polynomial.X ^ 8 +
    Polynomial.C (56816663352) * Polynomial.X ^ 7 +
    Polynomial.C (31249854276) * Polynomial.X ^ 6 +
    Polynomial.C (13747181248) * Polynomial.X ^ 5 +
    Polynomial.C (4872658249) * Polynomial.X ^ 4 +
    Polynomial.C (1385192140) * Polynomial.X ^ 3 +
    Polynomial.C (306048662) * Polynomial.X ^ 2 +
    Polynomial.C (47909588) * Polynomial.X ^ 1 +
    Polynomial.C (4146719) * Polynomial.X ^ 0

private lemma twelfth_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt twelfthNumPoly (twelfthNumPolyDeriv r) r := by
  have h := twelfthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => twelfthGapNumPolynomial.eval x) = twelfthNumPoly := by
    funext x
    simp [twelfthGapNumPolynomial, twelfthNumPoly] ; ring
  rw [hfun] at h
  convert h using 1
  simp [twelfthGapNumPolynomial, twelfthNumPolyDeriv]
  ring

private lemma twelfth_gapNumeratorDeriv_neg_of_ge_11 {r : ℝ}
    (hr : 11 ≤ r) :
    twelfthNumPolyDeriv r < 0 := by
  let s : ℝ := r - 11
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -twelfthNumPolyDeriv r =
        (  48942547481122352323020980224
          + 1202355603811989678151793901568 * s
          + 2089038295945417467887196831744 * s ^ 2
          + 1773722059109823544860238544896 * s ^ 3
          + 960219384247035971136384778240 * s ^ 4
          + 370365315012971684241208123392 * s ^ 5
          + 108086560437585045037323270144 * s ^ 6
          + 24761022936367567862447533056 * s ^ 7
          + 4560695150848525431319155264 * s ^ 8
          + 686294715563250038548076000 * s ^ 9
          + 85267719051905559854007752 * s ^ 10
          + 8803294614603366718417356 * s ^ 11
          + 757555349654631729251336 * s ^ 12
          + 54335188583100135314912 * s ^ 13
          + 3238172807705481729600 * s ^ 14
          + 159311962380682924032 * s ^ 15
          + 6401843590420033536 * s ^ 16
          + 206750996740620288 * s ^ 17
          + 5237694209228800 * s ^ 18
          + 100267139399680 * s ^ 19
          + 1364007321600 * s ^ 20
          + 11753488384 * s ^ 21
          + 48234496 * s ^ 22) := by
    unfold twelfthNumPolyDeriv
    dsimp [s]
    ring
  have hpos : 0 < -twelfthNumPolyDeriv r := by
    rw [hrep]
    positivity
  linarith

private lemma twelfth_gapNumerator_strictAntiOn_Ici_11 :
    StrictAntiOn twelfthNumPoly (Ici (11 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := twelfthNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (twelfth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (twelfth_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 11 < x at hx
    exact twelfth_gapNumeratorDeriv_neg_of_ge_11 hx.le

private lemma twelfthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapTwelfthDeriv r = 0 ↔ twelfthNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapTwelfthDeriv at h
    change 155925 * twelfthNumPoly r /
      (2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h155925 | hN
      · norm_num at h155925
      · exact hN
    · exact absurd hden (twelfthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapTwelfthDeriv
    change 155925 * twelfthNumPoly r /
      (2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The twelfth derivative has exactly one zero in `(11, 12)`. -/
theorem existsUnique_middleCubicNormalizedGapTwelfthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (11 : ℝ) 12 ∧
      middleCubicNormalizedGapTwelfthDeriv r = 0 := by
  have ha : (11 : ℝ) ≤ 12 := by norm_num
  have hcont : ContinuousOn (fun x => -twelfthNumPoly x) (Icc (11 : ℝ) 12) := by
    intro x hx
    exact (twelfth_gapNumerator_hasDerivAt x).neg.continuousAt.continuousWithinAt
  have hfa : -twelfthNumPoly (11 : ℝ) < 0 := by
    have h := twelfth_gapNumerator_pos_of_le_11 (r := (11 : ℝ)) (by norm_num) le_rfl
    linarith
  have hfb : 0 < -twelfthNumPoly (12 : ℝ) := by
    have h := twelfth_gapNumerator_neg_of_ge_12 (r := (12 : ℝ)) le_rfl
    linarith
  have hmem : (0 : ℝ) ∈ Ioo (-twelfthNumPoly (11 : ℝ))
      (-twelfthNumPoly (12 : ℝ)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : twelfthNumPoly x = 0 := by
    dsimp at hxval
    linarith
  have hxzero : middleCubicNormalizedGapTwelfthDeriv x = 0 :=
    (twelfthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : twelfthNumPoly y = 0 :=
    (twelfthDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := twelfth_gapNumerator_strictAntiOn_Ici_11
  have hxI : x ∈ Ici (11 : ℝ) := hxmem.1.le
  have hyI : y ∈ Ici (11 : ℝ) := hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)


/-- Exact twelfth derivative at `0`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_zero :
    middleCubicNormalizedGapTwelfthDeriv 0 = 646577160075 / 2048 := by
  unfold middleCubicNormalizedGapTwelfthDeriv
  norm_num


private lemma twelfth_gapSqrt_fiftyfive_fiftysevenths :
    Real.sqrt ((55 / 57 : ℝ) ^ 2 + 55 / 57 + 1) = 97 / 57 := by
  rw [show (55 / 57 : ℝ) ^ 2 + 55 / 57 + 1 =
    (97 / 57) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact twelfth derivative at the fresh Eisenstein root ratio `55/57`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_fiftyfive_fiftysevenths :
    middleCubicNormalizedGapTwelfthDeriv (55 / 57) = 5784284341780242297411615849406118884733573090206120735652023435559383275 / 151062334001831149034421683713912676752629355931261932452988212740096 := by
  unfold middleCubicNormalizedGapTwelfthDeriv
  rw [twelfth_gapSqrt_fiftyfive_fiftysevenths]
  norm_num


private lemma twelfth_gapSqrt_fiftyseven_fiftyfifths :
    Real.sqrt ((57 / 55 : ℝ) ^ 2 + 57 / 55 + 1) = 97 / 55 := by
  rw [show (57 / 55 : ℝ) ^ 2 + 57 / 55 + 1 =
    (97 / 55) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact twelfth derivative at the fresh Eisenstein root ratio `57/55`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_fiftyseven_fiftyfifths :
    middleCubicNormalizedGapTwelfthDeriv (57 / 55) = 3777564034678753941039358465592900532502988478146892432120929901123046875 / 151062334001831149034421683713912676752629355931261932452988212740096 := by
  unfold middleCubicNormalizedGapTwelfthDeriv
  rw [twelfth_gapSqrt_fiftyseven_fiftyfifths]
  norm_num


private lemma twelfth_gapSqrt_sixtyfive_eightyeighths :
    Real.sqrt ((65 / 88 : ℝ) ^ 2 + 65 / 88 + 1) = 133 / 88 := by
  rw [show (65 / 88 : ℝ) ^ 2 + 65 / 88 + 1 =
    (133 / 88) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact twelfth derivative at the fresh Eisenstein root ratio `65/88`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_sixtyfive_eightyeighths :
    middleCubicNormalizedGapTwelfthDeriv (65 / 88) = 455614384394914356003661191795858107885328458551392618081608035662356178534400 / 2355817496918220484015440685674566591552698674627503372512699627024597191 := by
  unfold middleCubicNormalizedGapTwelfthDeriv
  rw [twelfth_gapSqrt_sixtyfive_eightyeighths]
  norm_num


private lemma twelfth_gapSqrt_eightyeight_sixtyfifths :
    Real.sqrt ((88 / 65 : ℝ) ^ 2 + 88 / 65 + 1) = 133 / 65 := by
  rw [show (88 / 65 : ℝ) ^ 2 + 88 / 65 + 1 =
    (133 / 65) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact twelfth derivative at the fresh Eisenstein root ratio `88/65`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_eightyeight_sixtyfifths :
    middleCubicNormalizedGapTwelfthDeriv (88 / 65) = 23733274529611871875702184733068947204135766793660791424085591824970123291015625 / 4824714233688515551263622524261512379499926885637126906906008836146375047168 := by
  unfold middleCubicNormalizedGapTwelfthDeriv
  rw [twelfth_gapSqrt_eightyeight_sixtyfifths]
  norm_num


end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTwelfthDerivatives

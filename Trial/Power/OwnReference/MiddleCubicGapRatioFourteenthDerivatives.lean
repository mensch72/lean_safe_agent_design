import Trial.Power.OwnReference.MiddleCubicGapRatioThirteenthDerivatives

/-!
# Fourteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit fourteenth derivative

`g^(14)(r) = 14189175 * M(r) / (8192 * (1+r)^15 * (r^2+r+1)^13 * sqrt (r^2+r+1))`,

where `M` is the primitive degree-twenty-seven polynomial below. A Bernstein
certificate shows `M > 0` on `[0, 13]`, and its derivative is strictly negative
on `[13, infinity)`, so `M` is strictly decreasing there; exact pointwise signs
at the fresh rational thresholds `40/3` and `67/5` give the unique zero bracket
`(40/3, 67/5)`, while `(13, 14)` is a wider unique zero bracket. Consequently
the thirteenth derivative is strictly increasing on `[0, 40/3]` and strictly
decreasing on `[67/5, infinity)`, with convexity on `[0, 40/3]` and concavity
on `[67/5, infinity)` for the twelfth derivative. Exact rational values are
recorded at zero and at the fresh Eisenstein root ratios `24/95`, `95/24`,
`69/91` and `91/69`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTwelfthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives

/-- The explicit fourteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapFourteenthDeriv (r : ℝ) : ℝ :=
  14189175 * (-16777216 * r ^ 27
    - 37748736 * r ^ 26
    + 1472200704 * r ^ 25
    + 17073438720 * r ^ 24
    + 100216995840 * r ^ 23
    + 388588142592 * r ^ 22
    + 1082369114112 * r ^ 21
    + 2235354181632 * r ^ 20
    + 3429938603520 * r ^ 19
    + 3798820671360 * r ^ 18
    + 2803946910336 * r ^ 17
    + 1220862189456 * r ^ 16
    + 951970835556 * r ^ 15
    + 3282913574415 * r ^ 14
    + 7312759657290 * r ^ 13
    + 10525687601121 * r ^ 12
    + 11010274538976 * r ^ 11
    + 8899164548271 * r ^ 10
    + 5761899957150 * r ^ 9
    + 3072806104185 * r ^ 8
    + 1388231040852 * r ^ 7
    + 547002341157 * r ^ 6
    + 191660676102 * r ^ 5
    + 59227874235 * r ^ 4
    + 15441852840 * r ^ 3
    + 3147200541 * r ^ 2
    + 444356946 * r
    + 33398491) /
    (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
      Real.sqrt (r ^ 2 + r + 1))

private def fourteenthGapNumPoly (r : ℝ) : ℝ :=
  -16777216 * r ^ 27
    - 37748736 * r ^ 26
    + 1472200704 * r ^ 25
    + 17073438720 * r ^ 24
    + 100216995840 * r ^ 23
    + 388588142592 * r ^ 22
    + 1082369114112 * r ^ 21
    + 2235354181632 * r ^ 20
    + 3429938603520 * r ^ 19
    + 3798820671360 * r ^ 18
    + 2803946910336 * r ^ 17
    + 1220862189456 * r ^ 16
    + 951970835556 * r ^ 15
    + 3282913574415 * r ^ 14
    + 7312759657290 * r ^ 13
    + 10525687601121 * r ^ 12
    + 11010274538976 * r ^ 11
    + 8899164548271 * r ^ 10
    + 5761899957150 * r ^ 9
    + 3072806104185 * r ^ 8
    + 1388231040852 * r ^ 7
    + 547002341157 * r ^ 6
    + 191660676102 * r ^ 5
    + 59227874235 * r ^ 4
    + 15441852840 * r ^ 3
    + 3147200541 * r ^ 2
    + 444356946 * r
    + 33398491

private def fourteenthGapNumPolyDeriv (r : ℝ) : ℝ :=
  -452984832 * r ^ 26
    - 981467136 * r ^ 25
    + 36805017600 * r ^ 24
    + 409762529280 * r ^ 23
    + 2304990904320 * r ^ 22
    + 8548939137024 * r ^ 21
    + 22729751396352 * r ^ 20
    + 44707083632640 * r ^ 19
    + 65168833466880 * r ^ 18
    + 68378772084480 * r ^ 17
    + 47667097475712 * r ^ 16
    + 19533795031296 * r ^ 15
    + 14279562533340 * r ^ 14
    + 45960790041810 * r ^ 13
    + 95065875544770 * r ^ 12
    + 126308251213452 * r ^ 11
    + 121113019928736 * r ^ 10
    + 88991645482710 * r ^ 9
    + 51857099614350 * r ^ 8
    + 24582448833480 * r ^ 7
    + 9717617285964 * r ^ 6
    + 3282014046942 * r ^ 5
    + 958303380510 * r ^ 4
    + 236911496940 * r ^ 3
    + 46325558520 * r ^ 2
    + 6294401082 * r
    + 444356946

private def fourteenthGapThirteenthNumPoly (r : ℝ) : ℝ :=
  4194304 * r ^ 25
    + 8388608 * r ^ 24
    - 317718528 * r ^ 23
    - 3395551232 * r ^ 22
    - 18404835328 * r ^ 21
    - 65891696640 * r ^ 20
    - 169525723136 * r ^ 19
    - 324341991424 * r ^ 18
    - 465675636096 * r ^ 17
    - 497773320704 * r ^ 16
    - 393248231200 * r ^ 15
    - 258896790792 * r ^ 14
    - 253406356973 * r ^ 13
    - 419089039327 * r ^ 12
    - 627412932558 * r ^ 11
    - 709578797786 * r ^ 10
    - 612997967719 * r ^ 9
    - 416158841061 * r ^ 8
    - 227447382644 * r ^ 7
    - 102207830116 * r ^ 6
    - 38464052907 * r ^ 5
    - 12239089721 * r ^ 4
    - 3250057534 * r ^ 3
    - 684244506 * r ^ 2
    - 101975009 * r
    - 8259235

private def fourteenthGapThirteenthNumPolyDeriv (r : ℝ) : ℝ :=
  104857600 * r ^ 24
    + 201326592 * r ^ 23
    - 7307526144 * r ^ 22
    - 74702127104 * r ^ 21
    - 386501541888 * r ^ 20
    - 1317833932800 * r ^ 19
    - 3220988739584 * r ^ 18
    - 5838155845632 * r ^ 17
    - 7916485813632 * r ^ 16
    - 7964373131264 * r ^ 15
    - 5898723468000 * r ^ 14
    - 3624555071088 * r ^ 13
    - 3294282640649 * r ^ 12
    - 5029068471924 * r ^ 11
    - 6901542258138 * r ^ 10
    - 7095787977860 * r ^ 9
    - 5516981709471 * r ^ 8
    - 3329270728488 * r ^ 7
    - 1592131678508 * r ^ 6
    - 613246980696 * r ^ 5
    - 192320264535 * r ^ 4
    - 48956358884 * r ^ 3
    - 9750172602 * r ^ 2
    - 1368489012 * r
    - 101975009

private lemma fourteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_fourteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_fourteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_fourteenth_gapRadicand r).sqrt (fourteenth_gapRadicand_pos r).ne'

private noncomputable def fourteenthGapThirteenthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (4194304) * Polynomial.X ^ 25
    + Polynomial.C (8388608) * Polynomial.X ^ 24
    + Polynomial.C (-317718528) * Polynomial.X ^ 23
    + Polynomial.C (-3395551232) * Polynomial.X ^ 22
    + Polynomial.C (-18404835328) * Polynomial.X ^ 21
    + Polynomial.C (-65891696640) * Polynomial.X ^ 20
    + Polynomial.C (-169525723136) * Polynomial.X ^ 19
    + Polynomial.C (-324341991424) * Polynomial.X ^ 18
    + Polynomial.C (-465675636096) * Polynomial.X ^ 17
    + Polynomial.C (-497773320704) * Polynomial.X ^ 16
    + Polynomial.C (-393248231200) * Polynomial.X ^ 15
    + Polynomial.C (-258896790792) * Polynomial.X ^ 14
    + Polynomial.C (-253406356973) * Polynomial.X ^ 13
    + Polynomial.C (-419089039327) * Polynomial.X ^ 12
    + Polynomial.C (-627412932558) * Polynomial.X ^ 11
    + Polynomial.C (-709578797786) * Polynomial.X ^ 10
    + Polynomial.C (-612997967719) * Polynomial.X ^ 9
    + Polynomial.C (-416158841061) * Polynomial.X ^ 8
    + Polynomial.C (-227447382644) * Polynomial.X ^ 7
    + Polynomial.C (-102207830116) * Polynomial.X ^ 6
    + Polynomial.C (-38464052907) * Polynomial.X ^ 5
    + Polynomial.C (-12239089721) * Polynomial.X ^ 4
    + Polynomial.C (-3250057534) * Polynomial.X ^ 3
    + Polynomial.C (-684244506) * Polynomial.X ^ 2
    + Polynomial.C (-101975009) * Polynomial.X
    + Polynomial.C (-8259235)

private lemma fourteenthGapThirteenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt fourteenthGapThirteenthNumPoly
      (fourteenthGapThirteenthNumPolyDeriv r) r := by
  have h := fourteenthGapThirteenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => fourteenthGapThirteenthNumPolynomial.eval x) =
      fourteenthGapThirteenthNumPoly := by
    funext x
    simp [fourteenthGapThirteenthNumPolynomial, fourteenthGapThirteenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [fourteenthGapThirteenthNumPolynomial, fourteenthGapThirteenthNumPolyDeriv]; ring

private noncomputable def fourteenthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-16777216) * Polynomial.X ^ 27
    + Polynomial.C (-37748736) * Polynomial.X ^ 26
    + Polynomial.C (1472200704) * Polynomial.X ^ 25
    + Polynomial.C (17073438720) * Polynomial.X ^ 24
    + Polynomial.C (100216995840) * Polynomial.X ^ 23
    + Polynomial.C (388588142592) * Polynomial.X ^ 22
    + Polynomial.C (1082369114112) * Polynomial.X ^ 21
    + Polynomial.C (2235354181632) * Polynomial.X ^ 20
    + Polynomial.C (3429938603520) * Polynomial.X ^ 19
    + Polynomial.C (3798820671360) * Polynomial.X ^ 18
    + Polynomial.C (2803946910336) * Polynomial.X ^ 17
    + Polynomial.C (1220862189456) * Polynomial.X ^ 16
    + Polynomial.C (951970835556) * Polynomial.X ^ 15
    + Polynomial.C (3282913574415) * Polynomial.X ^ 14
    + Polynomial.C (7312759657290) * Polynomial.X ^ 13
    + Polynomial.C (10525687601121) * Polynomial.X ^ 12
    + Polynomial.C (11010274538976) * Polynomial.X ^ 11
    + Polynomial.C (8899164548271) * Polynomial.X ^ 10
    + Polynomial.C (5761899957150) * Polynomial.X ^ 9
    + Polynomial.C (3072806104185) * Polynomial.X ^ 8
    + Polynomial.C (1388231040852) * Polynomial.X ^ 7
    + Polynomial.C (547002341157) * Polynomial.X ^ 6
    + Polynomial.C (191660676102) * Polynomial.X ^ 5
    + Polynomial.C (59227874235) * Polynomial.X ^ 4
    + Polynomial.C (15441852840) * Polynomial.X ^ 3
    + Polynomial.C (3147200541) * Polynomial.X ^ 2
    + Polynomial.C (444356946) * Polynomial.X
    + Polynomial.C (33398491)

private lemma fourteenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt fourteenthGapNumPoly (fourteenthGapNumPolyDeriv r) r := by
  have h := fourteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => fourteenthGapNumPolynomial.eval x) =
      fourteenthGapNumPoly := by
    funext x
    simp [fourteenthGapNumPolynomial, fourteenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [fourteenthGapNumPolynomial, fourteenthGapNumPolyDeriv]; ring

private lemma fourteenth_thirteenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 2027025 * fourteenthGapThirteenthNumPoly x)
      (2027025 * fourteenthGapThirteenthNumPolyDeriv r) r :=
  (fourteenthGapThirteenthNumPoly_hasDerivAt r).const_mul 2027025

private lemma fourteenth_thirteenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 4096 * (1 + x) ^ 14 * (x ^ 2 + x + 1) ^ 12 *
        Real.sqrt (x ^ 2 + x + 1))
      (4096 * ((14 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 12 +
          (1 + r) ^ 14 * (12 * (r ^ 2 + r + 1) ^ 11 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        4096 * ((1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow14 : HasDerivAt (fun x : ℝ => (1 + x) ^ 14)
      (14 * (1 + r) ^ 13) r := by
    convert hone.pow 14 using 1
    norm_num
  have hQ := hasDerivAt_fourteenth_gapRadicand r
  have hQ12 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 12)
      (12 * (r ^ 2 + r + 1) ^ 11 * (2 * r + 1)) r := by
    convert hQ.pow 12 using 1
  have hsqrt := hasDerivAt_fourteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 14 * (x ^ 2 + x + 1) ^ 12)
      (14 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 12 +
        (1 + r) ^ 14 * (12 * (r ^ 2 + r + 1) ^ 11 * (2 * r + 1))) r :=
    hpow14.mul hQ12
  have h := (hprod.const_mul 4096).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit thirteenth-derivative function has the stated fourteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapThirteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapThirteenthDeriv
      (middleCubicNormalizedGapFourteenthDeriv r) r := by
  have hN := fourteenth_thirteenthNumerator_hasDerivAt r
  have hD := fourteenth_thirteenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (fourteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (fourteenth_gapRadicand_pos r).ne'
  have hD0 :
      4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapThirteenthDeriv =
      fun x : ℝ => 2027025 * fourteenthGapThirteenthNumPoly x /
        (4096 * (1 + x) ^ 14 * (x ^ 2 + x + 1) ^ 12 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapThirteenthDeriv fourteenthGapThirteenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapFourteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (fourteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold fourteenthGapThirteenthNumPoly fourteenthGapThirteenthNumPolyDeriv
  ring

/-- The explicit thirteenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapThirteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapThirteenthDeriv r =
      middleCubicNormalizedGapFourteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hr).deriv

/-- The genuine fourteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_fourteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))))
      (middleCubicNormalizedGapFourteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_thirteenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated fourteenth derivative equals the explicit closed form. -/
theorem deriv_fourteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))))) r = middleCubicNormalizedGapFourteenthDeriv r :=
  (hasDerivAt_fourteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma fourteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fourteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma fourteenth_gapNumerator_pos_of_le_13 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 13) :
    0 < fourteenthGapNumPoly r := by
  have hrep :
      (1192533292512492016559195008117 : ℝ) * fourteenthGapNumPoly r =
        (33398491 * (13 - r) ^ 27
          + 6678399555 * r * (13 - r) ^ 26
          + 693792409518 * r ^ 2 * (13 - r) ^ 25
          + 49197771658230 * r ^ 3 * (13 - r) ^ 24
          + 2680993808293905 * r ^ 4 * (13 - r) ^ 23
          + 120745116753750801 * r ^ 5 * (13 - r) ^ 22
          + 4709606193093099480 * r ^ 6 * (13 - r) ^ 21
          + 162379664946166330728 * r ^ 7 * (13 - r) ^ 20
          + 4929338167217048738205 * r ^ 8 * (13 - r) ^ 19
          + 129371793194427003833925 * r ^ 9 * (13 - r) ^ 18
          + 2872452040584163817262678 * r ^ 10 * (13 - r) ^ 17
          + 52847226579033124061474430 * r ^ 11 * (13 - r) ^ 16
          + 788873094149879793613665639 * r ^ 12 * (13 - r) ^ 15
          + 9315207412029565575464492055 * r ^ 13 * (13 - r) ^ 14
          + 84251707442405054445804368580 * r ^ 14 * (13 - r) ^ 13
          + 574673414556304064540105769540 * r ^ 15 * (13 - r) ^ 12
          + 3649810968779593001598893006640 * r ^ 16 * (13 - r) ^ 11
          + 43242662650693150093512891325680 * r ^ 17 * (13 - r) ^ 10
          + 740314467147149503506833411062080 * r ^ 18 * (13 - r) ^ 9
          + 10133881849382636623993346678829120 * r ^ 19 * (13 - r) ^ 8
          + 101225252519561979148058617354290432 * r ^ 20 * (13 - r) ^ 7
          + 746623922579053029421161348695420160 * r ^ 21 * (13 - r) ^ 6
          + 4085887639049756259389281302620507136 * r ^ 22 * (13 - r) ^ 5
          + 16333212970930961396797862795236961280 * r ^ 23 * (13 - r) ^ 4
          + 45641049057514845738914002718209413120 * r ^ 24 * (13 - r) ^ 3
          + 80838694314465126367854129058655096832 * r ^ 25 * (13 - r) ^ 2
          + 70040811072315772655080197681968824320 * r ^ 26 * (13 - r)
          + 1933619518519476371131273820004335616 * r ^ 27) := by
    unfold fourteenthGapNumPoly
    ring
  have hL : (0 : ℝ) < 1192533292512492016559195008117 := by norm_num
  have h13 : 0 ≤ (13 : ℝ) - r := by linarith
  have hsum : 0 < (33398491 * (13 - r) ^ 27
          + 6678399555 * r * (13 - r) ^ 26
          + 693792409518 * r ^ 2 * (13 - r) ^ 25
          + 49197771658230 * r ^ 3 * (13 - r) ^ 24
          + 2680993808293905 * r ^ 4 * (13 - r) ^ 23
          + 120745116753750801 * r ^ 5 * (13 - r) ^ 22
          + 4709606193093099480 * r ^ 6 * (13 - r) ^ 21
          + 162379664946166330728 * r ^ 7 * (13 - r) ^ 20
          + 4929338167217048738205 * r ^ 8 * (13 - r) ^ 19
          + 129371793194427003833925 * r ^ 9 * (13 - r) ^ 18
          + 2872452040584163817262678 * r ^ 10 * (13 - r) ^ 17
          + 52847226579033124061474430 * r ^ 11 * (13 - r) ^ 16
          + 788873094149879793613665639 * r ^ 12 * (13 - r) ^ 15
          + 9315207412029565575464492055 * r ^ 13 * (13 - r) ^ 14
          + 84251707442405054445804368580 * r ^ 14 * (13 - r) ^ 13
          + 574673414556304064540105769540 * r ^ 15 * (13 - r) ^ 12
          + 3649810968779593001598893006640 * r ^ 16 * (13 - r) ^ 11
          + 43242662650693150093512891325680 * r ^ 17 * (13 - r) ^ 10
          + 740314467147149503506833411062080 * r ^ 18 * (13 - r) ^ 9
          + 10133881849382636623993346678829120 * r ^ 19 * (13 - r) ^ 8
          + 101225252519561979148058617354290432 * r ^ 20 * (13 - r) ^ 7
          + 746623922579053029421161348695420160 * r ^ 21 * (13 - r) ^ 6
          + 4085887639049756259389281302620507136 * r ^ 22 * (13 - r) ^ 5
          + 16333212970930961396797862795236961280 * r ^ 23 * (13 - r) ^ 4
          + 45641049057514845738914002718209413120 * r ^ 24 * (13 - r) ^ 3
          + 80838694314465126367854129058655096832 * r ^ 25 * (13 - r) ^ 2
          + 70040811072315772655080197681968824320 * r ^ 26 * (13 - r)
          + 1933619518519476371131273820004335616 * r ^ 27) := by
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hLM : (0 : ℝ) <
      (1192533292512492016559195008117 : ℝ) * fourteenthGapNumPoly r := by
    rw [hrep]
    exact hsum
  exact pos_of_mul_pos_right hLM hL.le

private lemma fourteenth_gapNumerator_at_thirteen_pos :
    0 < fourteenthGapNumPoly 13 := by
  unfold fourteenthGapNumPoly
  norm_num

private lemma fourteenth_gapNumerator_at_fourteen_neg :
    fourteenthGapNumPoly 14 < 0 := by
  unfold fourteenthGapNumPoly
  norm_num

private lemma fourteenth_gapNumerator_at_forty_thirds_pos :
    0 < fourteenthGapNumPoly (40 / 3) := by
  unfold fourteenthGapNumPoly
  norm_num

private lemma fourteenth_gapNumerator_at_sixtyseven_fifths_neg :
    fourteenthGapNumPoly (67 / 5) < 0 := by
  unfold fourteenthGapNumPoly
  norm_num

private lemma fourteenth_gapNumeratorDeriv_neg_of_ge_13 {r : ℝ} (hr : 13 ≤ r) :
    fourteenthGapNumPolyDeriv r < 0 := by
  let s : ℝ := r - 13
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -fourteenthGapNumPolyDeriv r =
        (1371775697868454664195061887834750976
          + 12562389852845074040203004731964645376 * s
          + 20662858713740160783638574100198932480 * s ^ 2
          + 17506183944270030603387214441635532800 * s ^ 3
          + 9659559652443695655102978324514805760 * s ^ 4
          + 3854271439657419847612907242913745408 * s ^ 5
          + 1179196876437957459735996508954242048 * s ^ 6
          + 287006147424917157421647805131025920 * s ^ 7
          + 56967667005856246740880838055480960 * s ^ 8
          + 9382907215178125660213596051996960 * s ^ 9
          + 1298338537960935907657154267742144 * s ^ 10
          + 152260964271737620569801785459664 * s ^ 11
          + 15224753474647932061133575147080 * s ^ 12
          + 1302882802695306774170978833350 * s ^ 13
          + 95594376544571598595716075300 * s ^ 14
          + 6013288313983724137798936320 * s ^ 15
          + 323686946101157963424397440 * s ^ 16
          + 14852225085228376907592960 * s ^ 17
          + 577348330146743909445120 * s ^ 18
          + 18843799643729835540480 * s ^ 19
          + 509895876483684827136 * s ^ 20
          + 11236295488860389376 * s ^ 21
          + 196536506168770560 * s ^ 22
          + 2625407413125120 * s ^ 23
          + 25162363699200 * s ^ 24
          + 154090340352 * s ^ 25
          + 452984832 * s ^ 26) := by
    unfold fourteenthGapNumPolyDeriv
    dsimp [s]
    ring
  have hpos : 0 < -fourteenthGapNumPolyDeriv r := by
    rw [hrep]
    positivity
  linarith

private lemma fourteenth_gapNumPoly_strictAntiOn_Ici_13 :
    StrictAntiOn fourteenthGapNumPoly (Ici (13 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := fourteenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (fourteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (fourteenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 13 < x at hx
    exact fourteenth_gapNumeratorDeriv_neg_of_ge_13 hx.le

private lemma fourteenth_gapNumerator_pos_of_le_forty_thirds {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 40 / 3) :
    0 < fourteenthGapNumPoly r := by
  by_cases h13 : r ≤ 13
  · exact fourteenth_gapNumerator_pos_of_le_13 hr h13
  · have h13lt : (13 : ℝ) < r := lt_of_not_ge h13
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hanti := fourteenth_gapNumPoly_strictAntiOn_Ici_13
        h13lt.le (by norm_num : (13 : ℝ) ≤ 40 / 3) hlt
      exact lt_trans fourteenth_gapNumerator_at_forty_thirds_pos hanti
    · rw [heq]
      exact fourteenth_gapNumerator_at_forty_thirds_pos

private lemma fourteenth_gapNumerator_neg_of_ge_sixtyseven_fifths {r : ℝ}
    (hr : 67 / 5 ≤ r) :
    fourteenthGapNumPoly r < 0 := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hanti := fourteenth_gapNumPoly_strictAntiOn_Ici_13
      (by norm_num : (13 : ℝ) ≤ 67 / 5)
      (le_trans (by norm_num : (13 : ℝ) ≤ 67 / 5) hr) hlt
    exact lt_trans hanti fourteenth_gapNumerator_at_sixtyseven_fifths_neg
  · rw [← heq]
    exact fourteenth_gapNumerator_at_sixtyseven_fifths_neg

private lemma fourteenth_gapNumerator_neg_of_ge_fourteen {r : ℝ} (hr : 14 ≤ r) :
    fourteenthGapNumPoly r < 0 :=
  fourteenth_gapNumerator_neg_of_ge_sixtyseven_fifths
    (le_trans (by norm_num : (67 / 5 : ℝ) ≤ 14) hr)

/-- The fourteenth derivative is strictly positive throughout `[0, 13]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_pos_of_le_13 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 13) :
    0 < middleCubicNormalizedGapFourteenthDeriv r := by
  have hnum : 0 < fourteenthGapNumPoly r :=
    fourteenth_gapNumerator_pos_of_le_13 hr hrle
  unfold middleCubicNormalizedGapFourteenthDeriv
  change 0 < 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (fourteenthGapDenominator_pos hr)

/-- Refined: the fourteenth derivative is strictly positive throughout `[0, 40/3]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_pos_of_le_forty_thirds {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 40 / 3) :
    0 < middleCubicNormalizedGapFourteenthDeriv r := by
  have hnum : 0 < fourteenthGapNumPoly r :=
    fourteenth_gapNumerator_pos_of_le_forty_thirds hr hrle
  unfold middleCubicNormalizedGapFourteenthDeriv
  change 0 < 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (fourteenthGapDenominator_pos hr)

/-- The fourteenth derivative is strictly negative throughout `[67/5, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_sixtyseven_fifths {r : ℝ}
    (hr : 67 / 5 ≤ r) :
    middleCubicNormalizedGapFourteenthDeriv r < 0 := by
  have hnum : fourteenthGapNumPoly r < 0 :=
    fourteenth_gapNumerator_neg_of_ge_sixtyseven_fifths hr
  unfold middleCubicNormalizedGapFourteenthDeriv
  change 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (fourteenthGapDenominator_pos (by linarith))

/-- The fourteenth derivative is strictly negative throughout `[14, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_fourteen {r : ℝ}
    (hr : 14 ≤ r) :
    middleCubicNormalizedGapFourteenthDeriv r < 0 := by
  have hnum : fourteenthGapNumPoly r < 0 :=
    fourteenth_gapNumerator_neg_of_ge_fourteen hr
  unfold middleCubicNormalizedGapFourteenthDeriv
  change 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (fourteenthGapDenominator_pos (by linarith))

private lemma fourteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapFourteenthDeriv r = 0 ↔ fourteenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapFourteenthDeriv at h
    change 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (fourteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapFourteenthDeriv
    change 14189175 * fourteenthGapNumPoly r /
      (8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_fourteenth_zero_between {a b : ℝ}
    (ha : 13 ≤ a) (hab : a < b)
    (hfa : 0 < fourteenthGapNumPoly a) (hfb : fourteenthGapNumPoly b < 0) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapFourteenthDeriv r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => -fourteenthGapNumPoly x) (Icc a b) := by
    intro x hx
    exact (fourteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt.neg
  have hmem : (0 : ℝ) ∈ Ioo (-fourteenthGapNumPoly a) (-fourteenthGapNumPoly b) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo hab.le hcont hmem
  have hxN : fourteenthGapNumPoly x = 0 := by linarith
  have hxzero : middleCubicNormalizedGapFourteenthDeriv x = 0 :=
    (fourteenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : fourteenthGapNumPoly y = 0 :=
    (fourteenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hanti := fourteenth_gapNumPoly_strictAntiOn_Ici_13
  have hxI : x ∈ Ici (13 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (13 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hy.1.1]
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hanti hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hanti hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

/-- The fourteenth derivative has exactly one zero in `(13, 14)`. -/
theorem existsUnique_middleCubicNormalizedGapFourteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (13 : ℝ) 14 ∧
      middleCubicNormalizedGapFourteenthDeriv r = 0 :=
  existsUnique_fourteenth_zero_between (by norm_num) (by norm_num)
    fourteenth_gapNumerator_at_thirteen_pos fourteenth_gapNumerator_at_fourteen_neg

/-- The fourteenth derivative has exactly one zero in the tighter fresh
rational bracket `(40/3, 67/5)`. -/
theorem existsUnique_middleCubicNormalizedGapFourteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((40 / 3 : ℝ)) ((67 / 5 : ℝ)) ∧
      middleCubicNormalizedGapFourteenthDeriv r = 0 :=
  existsUnique_fourteenth_zero_between (by norm_num) (by norm_num)
    fourteenth_gapNumerator_at_forty_thirds_pos
    fourteenth_gapNumerator_at_sixtyseven_fifths_neg

/-- The thirteenth derivative is strictly increasing on `[0, 13]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_strictMonoOn_Icc_zero_thirteen :
    StrictMonoOn middleCubicNormalizedGapThirteenthDeriv (Icc (0 : ℝ) 13) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFourteenthDeriv_pos_of_le_13 hx.1.le hx.2.le

/-- Refined: the thirteenth derivative is strictly increasing on `[0, 40/3]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_strictMonoOn_Icc_zero_forty_thirds :
    StrictMonoOn middleCubicNormalizedGapThirteenthDeriv (Icc (0 : ℝ) (40 / 3)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFourteenthDeriv_pos_of_le_forty_thirds hx.1.le hx.2.le

/-- The thirteenth derivative is strictly decreasing on `[67/5, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_strictAntiOn_Ici_sixtyseven_fifths :
    StrictAntiOn middleCubicNormalizedGapThirteenthDeriv (Ici ((67 / 5 : ℝ))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (67 / 5 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (67 / 5 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (67 / 5 : ℝ) < x at hx
    exact middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_sixtyseven_fifths hx.le

/-- The thirteenth derivative is strictly decreasing on `[14, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_strictAntiOn_Ici_fourteen :
    StrictAntiOn middleCubicNormalizedGapThirteenthDeriv (Ici (14 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (14 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (14 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (14 : ℝ) < x at hx
    exact middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_fourteen hx.le

/-- The twelfth derivative is convex on `[0, 13]`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_convexOn_Icc_zero_thirteen :
    ConvexOn ℝ (Icc (0 : ℝ) 13) middleCubicNormalizedGapTwelfthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirteenthDeriv)
    (f'' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFourteenthDeriv_pos_of_le_13 hx.1.le hx.2.le).le

/-- Refined: the twelfth derivative is convex on `[0, 40/3]`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_convexOn_Icc_zero_forty_thirds :
    ConvexOn ℝ (Icc (0 : ℝ) (40 / 3)) middleCubicNormalizedGapTwelfthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirteenthDeriv)
    (f'' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFourteenthDeriv_pos_of_le_forty_thirds hx.1.le hx.2.le).le

/-- The twelfth derivative is concave on `[67/5, infinity)`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_concaveOn_Ici_sixtyseven_fifths :
    ConcaveOn ℝ (Ici ((67 / 5 : ℝ))) middleCubicNormalizedGapTwelfthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirteenthDeriv)
    (f'' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (67 / 5 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (67 / 5 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (67 / 5 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (67 / 5 : ℝ) < x at hx
    exact (middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_sixtyseven_fifths hx.le).le

/-- The twelfth derivative is concave on `[14, infinity)`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_concaveOn_Ici_fourteen :
    ConcaveOn ℝ (Ici (14 : ℝ)) middleCubicNormalizedGapTwelfthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirteenthDeriv)
    (f'' := middleCubicNormalizedGapFourteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (14 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (14 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (14 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (14 : ℝ) < x at hx
    exact (middleCubicNormalizedGapFourteenthDeriv_neg_of_ge_fourteen hx.le).le

/-- Exact fourteenth derivative at `0`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_zero :
    middleCubicNormalizedGapFourteenthDeriv 0 = 473897033534925 / 8192 := by
  unfold middleCubicNormalizedGapFourteenthDeriv
  norm_num

private lemma fourteenth_gapSqrt_twentyfour_ninetyfifths :
    Real.sqrt ((24 / 95 : ℝ) ^ 2 + 24 / 95 + 1) = 109 / 95 := by
  rw [show (24 / 95 : ℝ) ^ 2 + 24 / 95 + 1 = (109 / 95) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fourteenth derivative at the fresh Eisenstein root ratio `24/95`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_twentyfour_ninetyfifths :
    middleCubicNormalizedGapFourteenthDeriv (24 / 95) =
      45532630375944233215963884263563646891152438912081719528166552922293092436528048547101593017578125 / 23276288362379754132501008834272951985871676046194390361946907919664637450216015590350848 := by
  unfold middleCubicNormalizedGapFourteenthDeriv
  rw [fourteenth_gapSqrt_twentyfour_ninetyfifths]
  norm_num

private lemma fourteenth_gapSqrt_ninetyfive_twentyfourths :
    Real.sqrt ((95 / 24 : ℝ) ^ 2 + 95 / 24 + 1) = 109 / 24 := by
  rw [show (95 / 24 : ℝ) ^ 2 + 95 / 24 + 1 = (109 / 24) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fourteenth derivative at the fresh Eisenstein root ratio `95/24`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_ninetyfive_twentyfourths :
    middleCubicNormalizedGapFourteenthDeriv (95 / 24) =
      7396252886663230244243430058295818800921043961746829131314802439923881939626989977600 / 2841343794235809830627564554964959959212851079857713667229847158162187188747072215619 := by
  unfold middleCubicNormalizedGapFourteenthDeriv
  rw [fourteenth_gapSqrt_ninetyfive_twentyfourths]
  norm_num

private lemma fourteenth_gapSqrt_sixtynine_ninetyfirsts :
    Real.sqrt ((69 / 91 : ℝ) ^ 2 + 69 / 91 + 1) = 139 / 91 := by
  rw [show (69 / 91 : ℝ) ^ 2 + 69 / 91 + 1 = (139 / 91) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fourteenth derivative at the fresh Eisenstein root ratio `69/91`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_sixtynine_ninetyfirsts :
    middleCubicNormalizedGapFourteenthDeriv (69 / 91) =
      978446273128691517923806039488339771999914040277567184130935116240320861936095615525333319207 / 81827520212926594276214917185543984874101368751664062371893322842070056960000000000000 := by
  unfold middleCubicNormalizedGapFourteenthDeriv
  rw [fourteenth_gapSqrt_sixtynine_ninetyfirsts]
  norm_num

private lemma fourteenth_gapSqrt_ninetyone_sixtyninths :
    Real.sqrt ((91 / 69 : ℝ) ^ 2 + 91 / 69 + 1) = 139 / 69 := by
  rw [show (91 / 69 : ℝ) ^ 2 + 91 / 69 + 1 = (139 / 69) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fourteenth derivative at the fresh Eisenstein root ratio `91/69`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_ninetyone_sixtyninths :
    middleCubicNormalizedGapFourteenthDeriv (91 / 69) =
      11701377188661008384749201047271105027025909409518922409673855761575922791819898336402030407 / 81827520212926594276214917185543984874101368751664062371893322842070056960000000000000 := by
  unfold middleCubicNormalizedGapFourteenthDeriv
  rw [fourteenth_gapSqrt_ninetyone_sixtyninths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives

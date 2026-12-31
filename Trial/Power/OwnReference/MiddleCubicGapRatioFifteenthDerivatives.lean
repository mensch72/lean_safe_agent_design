import Trial.Power.OwnReference.MiddleCubicGapRatioFourteenthDerivatives

/-!
# Fifteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit fifteenth derivative

`g^(15)(r) = 212837625 * N(r) / (16384 * (1+r)^16 * (r^2+r+1)^14 * sqrt (r^2+r+1))`,

where `N` is the primitive degree-twenty-nine polynomial below. A Bernstein
certificate shows `N < 0` on `[0, 14]`, and a shifted expansion shows that
`N' > 0` on `[14, infinity)`; exact pointwise signs at the fresh rational
thresholds `143/10` and `43/3` give the unique zero bracket `(143/10, 43/3)`,
while `(14, 15)` is a wider unique zero bracket. Consequently the fourteenth
derivative is strictly decreasing on `[0, 143/10]` and strictly increasing on
`[43/3, infinity)`, with concavity on `[0, 143/10]` and convexity on
`[43/3, infinity)` for the thirteenth derivative. Exact rational values are
recorded at zero and at the fresh Eisenstein root ratios `56/115`, `115/56`,
`75/112` and `112/75`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives

set_option maxHeartbeats 1600000

/-- The explicit fifteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapFifteenthDeriv (r : ℝ) : ℝ :=
  212837625 * (
    33554432 * r ^ 29
    + 83886080 * r ^ 28
    - 3376414720 * r ^ 27
    - 42234544128 * r ^ 26
    - 266867048448 * r ^ 25
    - 1113878298624 * r ^ 24
    - 3337994010624 * r ^ 23
    - 7394889056256 * r ^ 22
    - 12050087402496 * r ^ 21
    - 13701239625216 * r ^ 20
    - 8917890064512 * r ^ 19
    + 217695067200 * r ^ 18
    + 3920934143880 * r ^ 17
    - 8567562833532 * r ^ 16
    - 37518453609759 * r ^ 15
    - 69181190957007 * r ^ 14
    - 86026503899331 * r ^ 13
    - 80788957501419 * r ^ 12
    - 60176209778595 * r ^ 11
    - 36676871288931 * r ^ 10
    - 18862964214999 * r ^ 9
    - 8514219888663 * r ^ 8
    - 3524393081997 * r ^ 7
    - 1370552176893 * r ^ 6
    - 490568633049 * r ^ 5
    - 152817037137 * r ^ 4
    - 38777287281 * r ^ 3
    - 7460891729 * r ^ 2
    - 977956565 * r
    - 67666673)
    / (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
      Real.sqrt (r ^ 2 + r + 1))
private def fifteenthGapNumPoly (r : ℝ) : ℝ :=
  33554432 * r ^ 29
  + 83886080 * r ^ 28
  - 3376414720 * r ^ 27
  - 42234544128 * r ^ 26
  - 266867048448 * r ^ 25
  - 1113878298624 * r ^ 24
  - 3337994010624 * r ^ 23
  - 7394889056256 * r ^ 22
  - 12050087402496 * r ^ 21
  - 13701239625216 * r ^ 20
  - 8917890064512 * r ^ 19
  + 217695067200 * r ^ 18
  + 3920934143880 * r ^ 17
  - 8567562833532 * r ^ 16
  - 37518453609759 * r ^ 15
  - 69181190957007 * r ^ 14
  - 86026503899331 * r ^ 13
  - 80788957501419 * r ^ 12
  - 60176209778595 * r ^ 11
  - 36676871288931 * r ^ 10
  - 18862964214999 * r ^ 9
  - 8514219888663 * r ^ 8
  - 3524393081997 * r ^ 7
  - 1370552176893 * r ^ 6
  - 490568633049 * r ^ 5
  - 152817037137 * r ^ 4
  - 38777287281 * r ^ 3
  - 7460891729 * r ^ 2
  - 977956565 * r
  - 67666673

private def fifteenthGapNumPolyDeriv (r : ℝ) : ℝ :=
  973078528 * r ^ 28
  + 2348810240 * r ^ 27
  - 91163197440 * r ^ 26
  - 1098098147328 * r ^ 25
  - 6671676211200 * r ^ 24
  - 26733079166976 * r ^ 23
  - 76773862244352 * r ^ 22
  - 162687559237632 * r ^ 21
  - 253051835452416 * r ^ 20
  - 274024792504320 * r ^ 19
  - 169439911225728 * r ^ 18
  + 3918511209600 * r ^ 17
  + 66655880445960 * r ^ 16
  - 137081005336512 * r ^ 15
  - 562776804146385 * r ^ 14
  - 968536673398098 * r ^ 13
  - 1118344550691303 * r ^ 12
  - 969467490017028 * r ^ 11
  - 661938307564545 * r ^ 10
  - 366768712889310 * r ^ 9
  - 169766677934991 * r ^ 8
  - 68113759109304 * r ^ 7
  - 24670751573979 * r ^ 6
  - 8223313061358 * r ^ 5
  - 2452843165245 * r ^ 4
  - 611268148548 * r ^ 3
  - 116331861843 * r ^ 2
  - 14921783458 * r
  - 977956565

private def fifteenthGapFourteenthNumPoly (r : ℝ) : ℝ :=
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

private def fifteenthGapFourteenthNumPolyDeriv (r : ℝ) : ℝ :=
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

private lemma fifteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_fifteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_fifteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_fifteenth_gapRadicand r).sqrt (fifteenth_gapRadicand_pos r).ne'

private noncomputable def fifteenthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (33554432) * Polynomial.X ^ 29    + Polynomial.C (83886080) * Polynomial.X ^ 28    + Polynomial.C (-3376414720) * Polynomial.X ^ 27    + Polynomial.C (-42234544128) * Polynomial.X ^ 26    + Polynomial.C (-266867048448) * Polynomial.X ^ 25    + Polynomial.C (-1113878298624) * Polynomial.X ^ 24    + Polynomial.C (-3337994010624) * Polynomial.X ^ 23    + Polynomial.C (-7394889056256) * Polynomial.X ^ 22    + Polynomial.C (-12050087402496) * Polynomial.X ^ 21    + Polynomial.C (-13701239625216) * Polynomial.X ^ 20    + Polynomial.C (-8917890064512) * Polynomial.X ^ 19    + Polynomial.C (217695067200) * Polynomial.X ^ 18    + Polynomial.C (3920934143880) * Polynomial.X ^ 17    + Polynomial.C (-8567562833532) * Polynomial.X ^ 16    + Polynomial.C (-37518453609759) * Polynomial.X ^ 15    + Polynomial.C (-69181190957007) * Polynomial.X ^ 14    + Polynomial.C (-86026503899331) * Polynomial.X ^ 13    + Polynomial.C (-80788957501419) * Polynomial.X ^ 12    + Polynomial.C (-60176209778595) * Polynomial.X ^ 11    + Polynomial.C (-36676871288931) * Polynomial.X ^ 10    + Polynomial.C (-18862964214999) * Polynomial.X ^ 9    + Polynomial.C (-8514219888663) * Polynomial.X ^ 8    + Polynomial.C (-3524393081997) * Polynomial.X ^ 7    + Polynomial.C (-1370552176893) * Polynomial.X ^ 6    + Polynomial.C (-490568633049) * Polynomial.X ^ 5    + Polynomial.C (-152817037137) * Polynomial.X ^ 4    + Polynomial.C (-38777287281) * Polynomial.X ^ 3    + Polynomial.C (-7460891729) * Polynomial.X ^ 2    + Polynomial.C (-977956565) * Polynomial.X    + Polynomial.C (-67666673)

private lemma fifteenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt fifteenthGapNumPoly
      (fifteenthGapNumPolyDeriv r) r := by
  have h := fifteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => fifteenthGapNumPolynomial.eval x) =
      fifteenthGapNumPoly := by
    funext x
    simp [fifteenthGapNumPolynomial, fifteenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [fifteenthGapNumPolynomial, fifteenthGapNumPolyDeriv]; ring

private noncomputable def fifteenthGapFourteenthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-16777216) * Polynomial.X ^ 27    + Polynomial.C (-37748736) * Polynomial.X ^ 26    + Polynomial.C (1472200704) * Polynomial.X ^ 25    + Polynomial.C (17073438720) * Polynomial.X ^ 24    + Polynomial.C (100216995840) * Polynomial.X ^ 23    + Polynomial.C (388588142592) * Polynomial.X ^ 22    + Polynomial.C (1082369114112) * Polynomial.X ^ 21    + Polynomial.C (2235354181632) * Polynomial.X ^ 20    + Polynomial.C (3429938603520) * Polynomial.X ^ 19    + Polynomial.C (3798820671360) * Polynomial.X ^ 18    + Polynomial.C (2803946910336) * Polynomial.X ^ 17    + Polynomial.C (1220862189456) * Polynomial.X ^ 16    + Polynomial.C (951970835556) * Polynomial.X ^ 15    + Polynomial.C (3282913574415) * Polynomial.X ^ 14    + Polynomial.C (7312759657290) * Polynomial.X ^ 13    + Polynomial.C (10525687601121) * Polynomial.X ^ 12    + Polynomial.C (11010274538976) * Polynomial.X ^ 11    + Polynomial.C (8899164548271) * Polynomial.X ^ 10    + Polynomial.C (5761899957150) * Polynomial.X ^ 9    + Polynomial.C (3072806104185) * Polynomial.X ^ 8    + Polynomial.C (1388231040852) * Polynomial.X ^ 7    + Polynomial.C (547002341157) * Polynomial.X ^ 6    + Polynomial.C (191660676102) * Polynomial.X ^ 5    + Polynomial.C (59227874235) * Polynomial.X ^ 4    + Polynomial.C (15441852840) * Polynomial.X ^ 3    + Polynomial.C (3147200541) * Polynomial.X ^ 2    + Polynomial.C (444356946) * Polynomial.X    + Polynomial.C (33398491)

private lemma fifteenthGapFourteenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt fifteenthGapFourteenthNumPoly
      (fifteenthGapFourteenthNumPolyDeriv r) r := by
  have h := fifteenthGapFourteenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => fifteenthGapFourteenthNumPolynomial.eval x) =
      fifteenthGapFourteenthNumPoly := by
    funext x
    simp [fifteenthGapFourteenthNumPolynomial, fifteenthGapFourteenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [fifteenthGapFourteenthNumPolynomial, fifteenthGapFourteenthNumPolyDeriv]; ring

private lemma fifteenth_fourteenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 14189175 * fifteenthGapFourteenthNumPoly x)
      (14189175 * fifteenthGapFourteenthNumPolyDeriv r) r :=
  (fifteenthGapFourteenthNumPoly_hasDerivAt r).const_mul 14189175

private lemma fifteenth_fourteenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 8192 * (1 + x) ^ 15 * (x ^ 2 + x + 1) ^ 13 *
        Real.sqrt (x ^ 2 + x + 1))
      (8192 * ((15 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 13 +
          (1 + r) ^ 15 * (13 * (r ^ 2 + r + 1) ^ 12 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        8192 * ((1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow15 : HasDerivAt (fun x : ℝ => (1 + x) ^ 15)
      (15 * (1 + r) ^ 14) r := by
    convert hone.pow 15 using 1
    norm_num
  have hQ := hasDerivAt_fifteenth_gapRadicand r
  have hQ13 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 13)
      (13 * (r ^ 2 + r + 1) ^ 12 * (2 * r + 1)) r := by
    convert hQ.pow 13 using 1
  have hsqrt := hasDerivAt_fifteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 15 * (x ^ 2 + x + 1) ^ 13)
      (15 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 13 +
        (1 + r) ^ 15 * (13 * (r ^ 2 + r + 1) ^ 12 * (2 * r + 1))) r :=
    hpow15.mul hQ13
  have h := (hprod.const_mul 8192).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit fourteenth-derivative function has the stated fifteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapFourteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapFourteenthDeriv
      (middleCubicNormalizedGapFifteenthDeriv r) r := by
  have hN := fifteenth_fourteenthNumerator_hasDerivAt r
  have hD := fifteenth_fourteenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (fifteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (fifteenth_gapRadicand_pos r).ne'
  have hD0 :
      8192 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 13 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapFourteenthDeriv =
      fun x : ℝ => 14189175 * fifteenthGapFourteenthNumPoly x /
        (8192 * (1 + x) ^ 15 * (x ^ 2 + x + 1) ^ 13 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapFourteenthDeriv fifteenthGapFourteenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapFifteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (fifteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold fifteenthGapFourteenthNumPoly fifteenthGapFourteenthNumPolyDeriv
  ring

/-- The explicit fourteenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapFourteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapFourteenthDeriv r =
      middleCubicNormalizedGapFifteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hr).deriv

/-- The genuine fifteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_fifteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))))))
      (middleCubicNormalizedGapFifteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_fourteenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated fifteenth derivative equals the explicit closed form. -/
theorem deriv_fifteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))))) r = middleCubicNormalizedGapFifteenthDeriv r :=
  (hasDerivAt_fifteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma fifteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fifteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma fifteenth_gapNumerator_neg_of_le_14 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 14) :
    fifteenthGapNumPoly r < 0 := by
  have hrep :
      (1728673739677471101567216945987584 : ℝ) * (-fifteenthGapNumPoly r) =
        67666673 * (14 - r) ^ 29
        + 15653725427 * r * (14 - r) ^ 28
        + 1873166421602 * r ^ 2 * (14 - r) ^ 27
        + 151310515494054 * r ^ 3 * (14 - r) ^ 26
        + 9196885740866523 * r ^ 4 * (14 - r) ^ 25
        + 449752347997861041 * r ^ 5 * (14 - r) ^ 24
        + 18716652160180302132 * r ^ 6 * (14 - r) ^ 23
        + 696906149834245731228 * r ^ 7 * (14 - r) ^ 22
        + 23965189953538515616377 * r ^ 8 * (14 - r) ^ 21
        + 760835786841131498878731 * r ^ 9 * (14 - r) ^ 20
        + 21718064098309874551732350 * r ^ 10 * (14 - r) ^ 19
        + 539121190573999431684096762 * r ^ 11 * (14 - r) ^ 18
        + 11311164790061346644528849307 * r ^ 12 * (14 - r) ^ 17
        + 195883266173070488103660887409 * r ^ 13 * (14 - r) ^ 16
        + 2730905174723638592215674578520 * r ^ 14 * (14 - r) ^ 15
        + 29561767199912505279192856751880 * r ^ 15 * (14 - r) ^ 14
        + 232637871857292455000117301605835 * r ^ 16 * (14 - r) ^ 13
        + 1161661613375193233671562356528065 * r ^ 17 * (14 - r) ^ 12
        + 3465320065769711197543148373096510 * r ^ 18 * (14 - r) ^ 11
        + 58518515759915949240237693570774330 * r ^ 19 * (14 - r) ^ 10
        + 1677685581714496668445232624867964585 * r ^ 20 * (14 - r) ^ 9
        + 26803465653320727909931709877948648795 * r ^ 21 * (14 - r) ^ 8
        + 281785083032741690979977738589915811380 * r ^ 22 * (14 - r) ^ 7
        + 2117841176500133279199603662202565553820 * r ^ 23 * (14 - r) ^ 6
        + 11673211393252360390211044813967365714635 * r ^ 24 * (14 - r) ^ 5
        + 46793178618982758231864341711062530241089 * r ^ 25 * (14 - r) ^ 4
        + 130908714530899667699268504233984114948898 * r ^ 26 * (14 - r) ^ 3
        + 231935631782283540819398043182709947693542 * r ^ 27 * (14 - r) ^ 2
        + 200528239899544587016455893864170502557153 * r ^ 28 * (14 - r)
        + 4515452091462524294323271199929774694019 * r ^ 29 := by
    unfold fifteenthGapNumPoly
    ring
  have hL : (0 : ℝ) < 1728673739677471101567216945987584 := by norm_num
  have h14 : 0 ≤ (14 : ℝ) - r := by linarith
  have hsum : 0 < (          67666673 * (14 - r) ^ 29
          + 15653725427 * r * (14 - r) ^ 28
          + 1873166421602 * r ^ 2 * (14 - r) ^ 27
          + 151310515494054 * r ^ 3 * (14 - r) ^ 26
          + 9196885740866523 * r ^ 4 * (14 - r) ^ 25
          + 449752347997861041 * r ^ 5 * (14 - r) ^ 24
          + 18716652160180302132 * r ^ 6 * (14 - r) ^ 23
          + 696906149834245731228 * r ^ 7 * (14 - r) ^ 22
          + 23965189953538515616377 * r ^ 8 * (14 - r) ^ 21
          + 760835786841131498878731 * r ^ 9 * (14 - r) ^ 20
          + 21718064098309874551732350 * r ^ 10 * (14 - r) ^ 19
          + 539121190573999431684096762 * r ^ 11 * (14 - r) ^ 18
          + 11311164790061346644528849307 * r ^ 12 * (14 - r) ^ 17
          + 195883266173070488103660887409 * r ^ 13 * (14 - r) ^ 16
          + 2730905174723638592215674578520 * r ^ 14 * (14 - r) ^ 15
          + 29561767199912505279192856751880 * r ^ 15 * (14 - r) ^ 14
          + 232637871857292455000117301605835 * r ^ 16 * (14 - r) ^ 13
          + 1161661613375193233671562356528065 * r ^ 17 * (14 - r) ^ 12
          + 3465320065769711197543148373096510 * r ^ 18 * (14 - r) ^ 11
          + 58518515759915949240237693570774330 * r ^ 19 * (14 - r) ^ 10
          + 1677685581714496668445232624867964585 * r ^ 20 * (14 - r) ^ 9
          + 26803465653320727909931709877948648795 * r ^ 21 * (14 - r) ^ 8
          + 281785083032741690979977738589915811380 * r ^ 22 * (14 - r) ^ 7
          + 2117841176500133279199603662202565553820 * r ^ 23 * (14 - r) ^ 6
          + 11673211393252360390211044813967365714635 * r ^ 24 * (14 - r) ^ 5
          + 46793178618982758231864341711062530241089 * r ^ 25 * (14 - r) ^ 4
          + 130908714530899667699268504233984114948898 * r ^ 26 * (14 - r) ^ 3
          + 231935631782283540819398043182709947693542 * r ^ 27 * (14 - r) ^ 2
          + 200528239899544587016455893864170502557153 * r ^ 28 * (14 - r)
          + 4515452091462524294323271199929774694019 * r ^ 29 ) := by
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hLM : (0 : ℝ) <
      (1728673739677471101567216945987584 : ℝ) * (-fifteenthGapNumPoly r) := by
    rw [hrep]
    exact hsum
  have hpos : 0 < -fifteenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
  linarith

private lemma fifteenth_gapNumerator_at_fourteen_neg :
    fifteenthGapNumPoly 14 < 0 := by
  unfold fifteenthGapNumPoly
  norm_num

private lemma fifteenth_gapNumerator_at_fifteen_pos :
    0 < fifteenthGapNumPoly 15 := by
  unfold fifteenthGapNumPoly
  norm_num

private lemma fifteenth_gapNumerator_at_143_10_neg :
    fifteenthGapNumPoly (143 / 10) < 0 := by
  unfold fifteenthGapNumPoly
  norm_num

private lemma fifteenth_gapNumerator_at_43_3_pos :
    0 < fifteenthGapNumPoly (43 / 3) := by
  unfold fifteenthGapNumPoly
  norm_num

private lemma fifteenth_gapNumPolyDeriv_pos_of_ge_14 {r : ℝ} (hr : 14 ≤ r) :
    0 < fifteenthGapNumPolyDeriv r := by
  let s : ℝ := r - 14
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : fifteenthGapNumPolyDeriv r =
        973078528 * s ^ 28
        + 383795593216 * s ^ 27
        + 72890129055744 * s ^ 26
        + 8874644874461184 * s ^ 25
        + 778045961424076800 * s ^ 24
        + 52300683687660355584 * s ^ 23
        + 2802635065608673591296 * s ^ 22
        + 122891489633632971423744 * s ^ 21
        + 4491025741134140177249280 * s ^ 20
        + 138609963858987509975623680 * s ^ 19
        + 3648079958028070465371309696 * s ^ 18
        + 82448831368108252209713316480 * s ^ 17
        + 1607912977006487243405757966600 * s ^ 16
        + 27141666662296353467940969443136 * s ^ 15
        + 397158768501390750847418909427375 * s ^ 14
        + 5038079364809477793214178770005930 * s ^ 13
        + 55325116337129110639950530637329505 * s ^ 12
        + 524379036386006481026790978275089620 * s ^ 11
        + 4269582548001885573786851055726047535 * s ^ 10
        + 29661474782143912613433189448331302950 * s ^ 9
        + 174174759889985658152356302293790872265 * s ^ 8
        + 853452888922877081512048760087392290840 * s ^ 7
        + 3428355517514867427650950735519812172485 * s ^ 6
        + 11011927776549744987238550141488444006230 * s ^ 5
        + 27263181373709848064605623266997068655675 * s ^ 4
        + 49107813195562738267990201753512267850644 * s ^ 3
        + 58129219456522996559408108149869390045789 * s ^ 2
        + 36220219757869184001491008957577302021786 * s
        + 4970009231937955891505787790443359745043 := by
    unfold fifteenthGapNumPolyDeriv
    dsimp [s]
    ring
  have hpos : 0 < (          973078528 * s ^ 28
          + 383795593216 * s ^ 27
          + 72890129055744 * s ^ 26
          + 8874644874461184 * s ^ 25
          + 778045961424076800 * s ^ 24
          + 52300683687660355584 * s ^ 23
          + 2802635065608673591296 * s ^ 22
          + 122891489633632971423744 * s ^ 21
          + 4491025741134140177249280 * s ^ 20
          + 138609963858987509975623680 * s ^ 19
          + 3648079958028070465371309696 * s ^ 18
          + 82448831368108252209713316480 * s ^ 17
          + 1607912977006487243405757966600 * s ^ 16
          + 27141666662296353467940969443136 * s ^ 15
          + 397158768501390750847418909427375 * s ^ 14
          + 5038079364809477793214178770005930 * s ^ 13
          + 55325116337129110639950530637329505 * s ^ 12
          + 524379036386006481026790978275089620 * s ^ 11
          + 4269582548001885573786851055726047535 * s ^ 10
          + 29661474782143912613433189448331302950 * s ^ 9
          + 174174759889985658152356302293790872265 * s ^ 8
          + 853452888922877081512048760087392290840 * s ^ 7
          + 3428355517514867427650950735519812172485 * s ^ 6
          + 11011927776549744987238550141488444006230 * s ^ 5
          + 27263181373709848064605623266997068655675 * s ^ 4
          + 49107813195562738267990201753512267850644 * s ^ 3
          + 58129219456522996559408108149869390045789 * s ^ 2
          + 36220219757869184001491008957577302021786 * s
          + 4970009231937955891505787790443359745043 ) := by
    positivity
  rw [hrep]
  exact hpos

private lemma fifteenth_gapNumPoly_strictMonoOn_Ici_14 :
    StrictMonoOn fifteenthGapNumPoly (Ici (14 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := fifteenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (fifteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (fifteenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 14 < x at hx
    exact fifteenth_gapNumPolyDeriv_pos_of_ge_14 hx.le

private lemma fifteenth_gapNumerator_neg_of_le_143_10 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 143 / 10) :
    fifteenthGapNumPoly r < 0 := by
  by_cases h14 : r ≤ 14
  · exact fifteenth_gapNumerator_neg_of_le_14 hr h14
  · have h14lt : (14 : ℝ) < r := lt_of_not_ge h14
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hmono := fifteenth_gapNumPoly_strictMonoOn_Ici_14
        h14lt.le (by norm_num : (14 : ℝ) ≤ 143 / 10) hlt
      exact lt_trans hmono fifteenth_gapNumerator_at_143_10_neg
    · rw [heq]
      exact fifteenth_gapNumerator_at_143_10_neg

private lemma fifteenth_gapNumerator_pos_of_ge_15 {r : ℝ} (hr : 15 ≤ r) :
    0 < fifteenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := fifteenth_gapNumPoly_strictMonoOn_Ici_14
      (by norm_num : (14 : ℝ) ≤ 15)
      (le_trans (by norm_num : (14 : ℝ) ≤ 15) hr) hlt
    exact lt_trans fifteenth_gapNumerator_at_fifteen_pos hmono
  · rw [← heq]
    exact fifteenth_gapNumerator_at_fifteen_pos

private lemma fifteenth_gapNumerator_pos_of_ge_43_3 {r : ℝ}
    (hr : 43 / 3 ≤ r) :
    0 < fifteenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := fifteenth_gapNumPoly_strictMonoOn_Ici_14
      (by norm_num : (14 : ℝ) ≤ 43 / 3)
      (le_trans (by norm_num : (14 : ℝ) ≤ 43 / 3) hr) hlt
    exact lt_trans fifteenth_gapNumerator_at_43_3_pos hmono
  · rw [← heq]
    exact fifteenth_gapNumerator_at_43_3_pos

/-- The fifteenth derivative is strictly negative throughout `[0, 14]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_neg_of_le_14 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 14) :
    middleCubicNormalizedGapFifteenthDeriv r < 0 := by
  have hnum : fifteenthGapNumPoly r < 0 :=
    fifteenth_gapNumerator_neg_of_le_14 hr hrle
  unfold middleCubicNormalizedGapFifteenthDeriv
  change 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (fifteenthGapDenominator_pos hr)

/-- Refined: the fifteenth derivative is strictly negative throughout `[0, 143/10]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_neg_of_le_143_10 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 143 / 10) :
    middleCubicNormalizedGapFifteenthDeriv r < 0 := by
  have hnum : fifteenthGapNumPoly r < 0 :=
    fifteenth_gapNumerator_neg_of_le_143_10 hr hrle
  unfold middleCubicNormalizedGapFifteenthDeriv
  change 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (fifteenthGapDenominator_pos hr)

/-- The fifteenth derivative is strictly positive throughout `[43/3, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_43_3 {r : ℝ}
    (hr : 43 / 3 ≤ r) :
    0 < middleCubicNormalizedGapFifteenthDeriv r := by
  have hnum : 0 < fifteenthGapNumPoly r :=
    fifteenth_gapNumerator_pos_of_ge_43_3 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapFifteenthDeriv
  change 0 < 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (fifteenthGapDenominator_pos hr0)

/-- The fifteenth derivative is strictly positive throughout `[15, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_15 {r : ℝ}
    (hr : 15 ≤ r) :
    0 < middleCubicNormalizedGapFifteenthDeriv r := by
  have hnum : 0 < fifteenthGapNumPoly r :=
    fifteenth_gapNumerator_pos_of_ge_15 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapFifteenthDeriv
  change 0 < 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (fifteenthGapDenominator_pos hr0)

private lemma fifteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapFifteenthDeriv r = 0 ↔ fifteenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapFifteenthDeriv at h
    change 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (fifteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapFifteenthDeriv
    change 212837625 * fifteenthGapNumPoly r /
      (16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_fifteenth_zero_between {a b : ℝ}
    (ha : 14 ≤ a) (hab : a < b)
    (hfa : fifteenthGapNumPoly a < 0) (hfb : 0 < fifteenthGapNumPoly b) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapFifteenthDeriv r = 0 := by
  have hcont : ContinuousOn fifteenthGapNumPoly (Icc a b) := by
    intro x hx
    exact (fifteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (fifteenthGapNumPoly a) (fifteenthGapNumPoly b) :=
    ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo hab.le hcont hmem
  have hxN : fifteenthGapNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapFifteenthDeriv x = 0 :=
    (fifteenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : fifteenthGapNumPoly y = 0 :=
    (fifteenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hmono := fifteenth_gapNumPoly_strictMonoOn_Ici_14
  have hxI : x ∈ Ici (14 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (14 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hy.1.1]
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

/-- The fifteenth derivative has exactly one zero in `(14, 15)`. -/
theorem existsUnique_middleCubicNormalizedGapFifteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (14 : ℝ) 15 ∧
      middleCubicNormalizedGapFifteenthDeriv r = 0 :=
  existsUnique_fifteenth_zero_between (by norm_num) (by norm_num)
    fifteenth_gapNumerator_at_fourteen_neg fifteenth_gapNumerator_at_fifteen_pos

/-- The fifteenth derivative has exactly one zero in the tighter fresh
rational bracket `(143/10, 43/3)`. -/
theorem existsUnique_middleCubicNormalizedGapFifteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((143 / 10 : ℝ)) ((43 / 3 : ℝ)) ∧
      middleCubicNormalizedGapFifteenthDeriv r = 0 :=
  existsUnique_fifteenth_zero_between (by norm_num) (by norm_num)
    fifteenth_gapNumerator_at_143_10_neg fifteenth_gapNumerator_at_43_3_pos

/-- The fourteenth derivative is strictly decreasing on `[0, 14]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_strictAntiOn_Icc_zero_14 :
    StrictAntiOn middleCubicNormalizedGapFourteenthDeriv (Icc (0 : ℝ) 14) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFifteenthDeriv_neg_of_le_14 hx.1.le hx.2.le

/-- Refined: the fourteenth derivative is strictly decreasing on `[0, 143/10]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_strictAntiOn_Icc_zero_143_10 :
    StrictAntiOn middleCubicNormalizedGapFourteenthDeriv (Icc (0 : ℝ) (143 / 10)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFifteenthDeriv_neg_of_le_143_10 hx.1.le hx.2.le

/-- The fourteenth derivative is strictly increasing on `[43/3, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_strictMonoOn_Ici_43_3 :
    StrictMonoOn middleCubicNormalizedGapFourteenthDeriv (Ici ((43 / 3 : ℝ))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (43 / 3 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (43 / 3 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (43 / 3 : ℝ) < x at hx
    exact middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_43_3 hx.le

/-- The fourteenth derivative is strictly increasing on `[15, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_strictMonoOn_Ici_15 :
    StrictMonoOn middleCubicNormalizedGapFourteenthDeriv (Ici (15 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (15 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    exact middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_15 hx.le

/-- The thirteenth derivative is concave on `[0, 14]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_concaveOn_Icc_zero_14 :
    ConcaveOn ℝ (Icc (0 : ℝ) 14) middleCubicNormalizedGapThirteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourteenthDeriv)
    (f'' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFifteenthDeriv_neg_of_le_14 hx.1.le hx.2.le).le

/-- Refined: the thirteenth derivative is concave on `[0, 143/10]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_concaveOn_Icc_zero_143_10 :
    ConcaveOn ℝ (Icc (0 : ℝ) (143 / 10)) middleCubicNormalizedGapThirteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourteenthDeriv)
    (f'' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFifteenthDeriv_neg_of_le_143_10 hx.1.le hx.2.le).le

/-- The thirteenth derivative is convex on `[43/3, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_convexOn_Ici_43_3 :
    ConvexOn ℝ (Ici ((43 / 3 : ℝ))) middleCubicNormalizedGapThirteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourteenthDeriv)
    (f'' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (43 / 3 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (43 / 3 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (43 / 3 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (43 / 3 : ℝ) < x at hx
    exact (middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_43_3 hx.le).le

/-- The thirteenth derivative is convex on `[15, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_convexOn_Ici_15 :
    ConvexOn ℝ (Ici (15 : ℝ)) middleCubicNormalizedGapThirteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourteenthDeriv)
    (f'' := middleCubicNormalizedGapFifteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (15 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapThirteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    exact (middleCubicNormalizedGapFifteenthDeriv_pos_of_ge_15 hx.le).le

/-- Exact fifteenth derivative at `0`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_zero :
    middleCubicNormalizedGapFifteenthDeriv 0 = -14402013972971625 / 16384 := by
  unfold middleCubicNormalizedGapFifteenthDeriv
  norm_num

private lemma fifteenth_gapSqrt_fiftysix_onehundredfifteenths :
    Real.sqrt ((56 / 115 : ℝ) ^ 2 + 56 / 115 + 1) = 151 / 115 := by
  rw [show (56 / 115 : ℝ) ^ 2 + 56 / 115 + 1 = (151 / 115) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fifteenth derivative at the fresh Eisenstein root ratio `56/115`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_fiftysix_onehundredfifteenths :
    middleCubicNormalizedGapFifteenthDeriv (56 / 115) =
      -94844330245225526491541850386104388906413442345910086486899177243871506234317183704133578789920444488525390625 / 55857681257435945644816131722354069400274190219280438454518633565301230296737748645423640442299957248 := by
  unfold middleCubicNormalizedGapFifteenthDeriv
  rw [fifteenth_gapSqrt_fiftysix_onehundredfifteenths]
  norm_num

private lemma fifteenth_gapSqrt_onehundredfifteen_fiftysixths :
    Real.sqrt ((115 / 56 : ℝ) ^ 2 + 115 / 56 + 1) = 151 / 56 := by
  rw [show (115 / 56 : ℝ) ^ 2 + 115 / 56 + 1 = (151 / 56) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fifteenth derivative at the fresh Eisenstein root ratio `115/56`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_onehundredfifteen_fiftysixths :
    middleCubicNormalizedGapFifteenthDeriv (115 / 56) =
      -61593129431664183679595284498930014621178987590322800286582675947941746735579773383979183676325888000 / 3409282303310299416797859602194462243669078992876003323640053318194655169478622353846657741839597 := by
  unfold middleCubicNormalizedGapFifteenthDeriv
  rw [fifteenth_gapSqrt_onehundredfifteen_fiftysixths]
  norm_num

private lemma fifteenth_gapSqrt_seventyfive_onehundredtwelfths :
    Real.sqrt ((75 / 112 : ℝ) ^ 2 + 75 / 112 + 1) = 163 / 112 := by
  rw [show (75 / 112 : ℝ) ^ 2 + 75 / 112 + 1 = (163 / 112) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fifteenth derivative at the fresh Eisenstein root ratio `75/112`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_seventyfive_onehundredtwelfths :
    middleCubicNormalizedGapFifteenthDeriv (75 / 112) =
      -811677952279921656491996851078930118159155878655744188892366923878455524008500303586676764712783952478208000 / 2894100092605760213134357416740922195982517264937694584922325385616901487390957072322619865611997113 := by
  unfold middleCubicNormalizedGapFifteenthDeriv
  rw [fifteenth_gapSqrt_seventyfive_onehundredtwelfths]
  norm_num

private lemma fifteenth_gapSqrt_onehundredtwelve_seventyfifths :
    Real.sqrt ((112 / 75 : ℝ) ^ 2 + 112 / 75 + 1) = 163 / 75 := by
  rw [show (112 / 75 : ℝ) ^ 2 + 112 / 75 + 1 = (163 / 75) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fifteenth derivative at the fresh Eisenstein root ratio `112/75`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_onehundredtwelve_seventyfifths :
    middleCubicNormalizedGapFifteenthDeriv (112 / 75) =
      -13502876815019645188174848186330406706343632562763824235397811962157322136740158440722734667360782623291015625 / 47416935917252775331993311915883269258977562868739188079367379117947313969413440672933803878186960699392 := by
  unfold middleCubicNormalizedGapFifteenthDeriv
  rw [fifteenth_gapSqrt_onehundredtwelve_seventyfifths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives

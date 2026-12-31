import Trial.Power.OwnReference.MiddleCubicGapRatioSeventeenthDerivatives

/-!
# Eighteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit eighteenth derivative

`g^(18)(r) = 32564156625 * N(r) / (131072 * (1+r)^19 * (r^2+r+1)^17 * sqrt (r^2+r+1))`,

where `N` is the primitive degree-thirty-five polynomial below. Two Bernstein
certificates show `N > 0` on `[0, 17]`, and a shifted expansion shows that
`-N' > 0` on `[17, infinity)`. Exact signs at `859/50` and `1719/100` give the
unique zero bracket `(859/50, 1719/100)`, while `(17, 18)` is a wider unique
zero bracket. The seventeenth derivative is strictly increasing on the positive
intervals and strictly decreasing on the negative intervals, with the
corresponding convexity/concavity refinements for the sixteenth derivative.
Exact values are recorded at zero and at the fresh Eisenstein ratios `23/120`,
`120/23`, `32/175` and `175/32`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives

set_option maxHeartbeats 16000000
set_option maxRecDepth 4000

/-- The explicit eighteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapEighteenthDeriv (r : ℝ) : ℝ :=
  32564156625 * (
    - 8589934592 * r ^ 35
      - 27917287424 * r ^ 34
      + 1241245548544 * r ^ 33
      + 18928994615296 * r ^ 32
      + 145056883277824 * r ^ 31
      + 733883008024576 * r ^ 30
      + 2660485480579072 * r ^ 29
      + 7069707752439808 * r ^ 28
      + 13420635283259392 * r ^ 27
      + 15808083934445568 * r ^ 26
      + 2199817397207040 * r ^ 25
      - 34863794241110016 * r ^ 24
      - 75561239924711424 * r ^ 23
      - 59520210755229696 * r ^ 22
      + 86045616466692096 * r ^ 21
      + 377847828054334656 * r ^ 20
      + 726696263556869748 * r ^ 19
      + 973310839513159377 * r ^ 18
      + 998441884576203858 * r ^ 17
      + 810005095627939317 * r ^ 16
      + 525777205317618336 * r ^ 15
      + 276353052608723220 * r ^ 14
      + 124185701658319320 * r ^ 13
      + 57404866811978580 * r ^ 12
      + 34527213567186120 * r ^ 11
      + 24370305681268974 * r ^ 10
      + 15762736455073548 * r ^ 9
      + 8436763175310422 * r ^ 8
      + 3675651866209088 * r ^ 7
      + 1310660545378532 * r ^ 6
      + 385195603306520 * r ^ 5
      + 93329535209348 * r ^ 4
      + 18359182356452 * r ^ 3
      + 2803278284873 * r ^ 2
      + 299472120242 * r
      + 17069564957
    )
    / (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
      Real.sqrt (r ^ 2 + r + 1))

private def eighteenthGapNumPoly (r : ℝ) : ℝ :=
- 8589934592 * r ^ 35
  - 27917287424 * r ^ 34
  + 1241245548544 * r ^ 33
  + 18928994615296 * r ^ 32
  + 145056883277824 * r ^ 31
  + 733883008024576 * r ^ 30
  + 2660485480579072 * r ^ 29
  + 7069707752439808 * r ^ 28
  + 13420635283259392 * r ^ 27
  + 15808083934445568 * r ^ 26
  + 2199817397207040 * r ^ 25
  - 34863794241110016 * r ^ 24
  - 75561239924711424 * r ^ 23
  - 59520210755229696 * r ^ 22
  + 86045616466692096 * r ^ 21
  + 377847828054334656 * r ^ 20
  + 726696263556869748 * r ^ 19
  + 973310839513159377 * r ^ 18
  + 998441884576203858 * r ^ 17
  + 810005095627939317 * r ^ 16
  + 525777205317618336 * r ^ 15
  + 276353052608723220 * r ^ 14
  + 124185701658319320 * r ^ 13
  + 57404866811978580 * r ^ 12
  + 34527213567186120 * r ^ 11
  + 24370305681268974 * r ^ 10
  + 15762736455073548 * r ^ 9
  + 8436763175310422 * r ^ 8
  + 3675651866209088 * r ^ 7
  + 1310660545378532 * r ^ 6
  + 385195603306520 * r ^ 5
  + 93329535209348 * r ^ 4
  + 18359182356452 * r ^ 3
  + 2803278284873 * r ^ 2
  + 299472120242 * r
  + 17069564957

private def eighteenthGapNumPolyDeriv (r : ℝ) : ℝ :=
- 300647710720 * r ^ 34
  - 949187772416 * r ^ 33
  + 40961103101952 * r ^ 32
  + 605727827689472 * r ^ 31
  + 4496763381612544 * r ^ 30
  + 22016490240737280 * r ^ 29
  + 77154078936793088 * r ^ 28
  + 197951817068314624 * r ^ 27
  + 362357152648003584 * r ^ 26
  + 411010182295584768 * r ^ 25
  + 54995434930176000 * r ^ 24
  - 836731061786640384 * r ^ 23
  - 1737908518268362752 * r ^ 22
  - 1309444636615053312 * r ^ 21
  + 1806957945800534016 * r ^ 20
  + 7556956561086693120 * r ^ 19
  + 13807229007580525212 * r ^ 18
  + 17519595111236868786 * r ^ 17
  + 16973512037795465586 * r ^ 16
  + 12960081530047029072 * r ^ 15
  + 7886658079764275040 * r ^ 14
  + 3868942736522125080 * r ^ 13
  + 1614414121558151160 * r ^ 12
  + 688858401743742960 * r ^ 11
  + 379799349239047320 * r ^ 10
  + 243703056812689740 * r ^ 9
  + 141864628095661932 * r ^ 8
  + 67494105402483376 * r ^ 7
  + 25729563063463616 * r ^ 6
  + 7863963272271192 * r ^ 5
  + 1925978016532600 * r ^ 4
  + 373318140837392 * r ^ 3
  + 55077547069356 * r ^ 2
  + 5606556569746 * r
  + 299472120242

private def eighteenthGapSeventeenthNumPoly (r : ℝ) : ℝ :=
2147483648 * r ^ 33
  + 6442450944 * r ^ 32
  - 277025390592 * r ^ 31
  - 3971234136064 * r ^ 30
  - 28653807206400 * r ^ 29
  - 136526809792512 * r ^ 28
  - 466442826809344 * r ^ 27
  - 1171319741743104 * r ^ 26
  - 2121376483639296 * r ^ 25
  - 2485345964654592 * r ^ 24
  - 884663598514176 * r ^ 23
  + 3080026166870016 * r ^ 22
  + 6594101006837760 * r ^ 21
  + 3503366404632576 * r ^ 20
  - 11447859906408960 * r ^ 19
  - 36510870382920288 * r ^ 18
  - 61471792662461901 * r ^ 17
  - 74081981926082691 * r ^ 16
  - 69153830354953224 * r ^ 15
  - 51664048985449368 * r ^ 14
  - 31562814821685948 * r ^ 13
  - 16287770732260644 * r ^ 12
  - 7633259760526488 * r ^ 11
  - 3665941013247048 * r ^ 10
  - 1935184873896414 * r ^ 9
  - 1039172953059234 * r ^ 8
  - 503267424510456 * r ^ 7
  - 205168695801320 * r ^ 6
  - 68477656586460 * r ^ 5
  - 18448585457988 * r ^ 4
  - 3937478511848 * r ^ 3
  - 639362209368 * r ^ 2
  - 71860491069 * r
  - 4309377779

private def eighteenthGapSeventeenthNumPolyDeriv (r : ℝ) : ℝ :=
70866960384 * r ^ 32
  + 206158430208 * r ^ 31
  - 8587787108352 * r ^ 30
  - 119137024081920 * r ^ 29
  - 830960408985600 * r ^ 28
  - 3822750674190336 * r ^ 27
  - 12593956323852288 * r ^ 26
  - 30454313285320704 * r ^ 25
  - 53034412090982400 * r ^ 24
  - 59648303151710208 * r ^ 23
  - 20347262765826048 * r ^ 22
  + 67760575671140352 * r ^ 21
  + 138476121143592960 * r ^ 20
  + 70067328092651520 * r ^ 19
  - 217509338221770240 * r ^ 18
  - 657195666892565184 * r ^ 17
  - 1045020475261852317 * r ^ 16
  - 1185311710817323056 * r ^ 15
  - 1037307455324298360 * r ^ 14
  - 723296685796291152 * r ^ 13
  - 410316592681917324 * r ^ 12
  - 195453248787127728 * r ^ 11
  - 83965857365791368 * r ^ 10
  - 36659410132470480 * r ^ 9
  - 17416663865067726 * r ^ 8
  - 8313383624473872 * r ^ 7
  - 3522871971573192 * r ^ 6
  - 1231012174807920 * r ^ 5
  - 342388282932300 * r ^ 4
  - 73794341831952 * r ^ 3
  - 11812435535544 * r ^ 2
  - 1278724418736 * r
  - 71860491069

private lemma eighteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_eighteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_eighteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_eighteenth_gapRadicand r).sqrt
    (eighteenth_gapRadicand_pos r).ne'

private noncomputable def eighteenthGapNumPolynomial : Polynomial ℝ :=
Polynomial.C (-8589934592) * Polynomial.X ^ 35
  + Polynomial.C (-27917287424) * Polynomial.X ^ 34
  + Polynomial.C (1241245548544) * Polynomial.X ^ 33
  + Polynomial.C (18928994615296) * Polynomial.X ^ 32
  + Polynomial.C (145056883277824) * Polynomial.X ^ 31
  + Polynomial.C (733883008024576) * Polynomial.X ^ 30
  + Polynomial.C (2660485480579072) * Polynomial.X ^ 29
  + Polynomial.C (7069707752439808) * Polynomial.X ^ 28
  + Polynomial.C (13420635283259392) * Polynomial.X ^ 27
  + Polynomial.C (15808083934445568) * Polynomial.X ^ 26
  + Polynomial.C (2199817397207040) * Polynomial.X ^ 25
  + Polynomial.C (-34863794241110016) * Polynomial.X ^ 24
  + Polynomial.C (-75561239924711424) * Polynomial.X ^ 23
  + Polynomial.C (-59520210755229696) * Polynomial.X ^ 22
  + Polynomial.C (86045616466692096) * Polynomial.X ^ 21
  + Polynomial.C (377847828054334656) * Polynomial.X ^ 20
  + Polynomial.C (726696263556869748) * Polynomial.X ^ 19
  + Polynomial.C (973310839513159377) * Polynomial.X ^ 18
  + Polynomial.C (998441884576203858) * Polynomial.X ^ 17
  + Polynomial.C (810005095627939317) * Polynomial.X ^ 16
  + Polynomial.C (525777205317618336) * Polynomial.X ^ 15
  + Polynomial.C (276353052608723220) * Polynomial.X ^ 14
  + Polynomial.C (124185701658319320) * Polynomial.X ^ 13
  + Polynomial.C (57404866811978580) * Polynomial.X ^ 12
  + Polynomial.C (34527213567186120) * Polynomial.X ^ 11
  + Polynomial.C (24370305681268974) * Polynomial.X ^ 10
  + Polynomial.C (15762736455073548) * Polynomial.X ^ 9
  + Polynomial.C (8436763175310422) * Polynomial.X ^ 8
  + Polynomial.C (3675651866209088) * Polynomial.X ^ 7
  + Polynomial.C (1310660545378532) * Polynomial.X ^ 6
  + Polynomial.C (385195603306520) * Polynomial.X ^ 5
  + Polynomial.C (93329535209348) * Polynomial.X ^ 4
  + Polynomial.C (18359182356452) * Polynomial.X ^ 3
  + Polynomial.C (2803278284873) * Polynomial.X ^ 2
  + Polynomial.C (299472120242) * Polynomial.X ^ 1
  + Polynomial.C (17069564957) * Polynomial.X ^ 0

private lemma eighteenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt eighteenthGapNumPoly (eighteenthGapNumPolyDeriv r) r := by
  have h := eighteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => eighteenthGapNumPolynomial.eval x) =
      eighteenthGapNumPoly := by
    funext x
    simp [eighteenthGapNumPolynomial, eighteenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [eighteenthGapNumPolynomial, eighteenthGapNumPolyDeriv]; ring

private noncomputable def eighteenthGapSeventeenthNumPolynomial : Polynomial ℝ :=
Polynomial.C (2147483648) * Polynomial.X ^ 33
  + Polynomial.C (6442450944) * Polynomial.X ^ 32
  + Polynomial.C (-277025390592) * Polynomial.X ^ 31
  + Polynomial.C (-3971234136064) * Polynomial.X ^ 30
  + Polynomial.C (-28653807206400) * Polynomial.X ^ 29
  + Polynomial.C (-136526809792512) * Polynomial.X ^ 28
  + Polynomial.C (-466442826809344) * Polynomial.X ^ 27
  + Polynomial.C (-1171319741743104) * Polynomial.X ^ 26
  + Polynomial.C (-2121376483639296) * Polynomial.X ^ 25
  + Polynomial.C (-2485345964654592) * Polynomial.X ^ 24
  + Polynomial.C (-884663598514176) * Polynomial.X ^ 23
  + Polynomial.C (3080026166870016) * Polynomial.X ^ 22
  + Polynomial.C (6594101006837760) * Polynomial.X ^ 21
  + Polynomial.C (3503366404632576) * Polynomial.X ^ 20
  + Polynomial.C (-11447859906408960) * Polynomial.X ^ 19
  + Polynomial.C (-36510870382920288) * Polynomial.X ^ 18
  + Polynomial.C (-61471792662461901) * Polynomial.X ^ 17
  + Polynomial.C (-74081981926082691) * Polynomial.X ^ 16
  + Polynomial.C (-69153830354953224) * Polynomial.X ^ 15
  + Polynomial.C (-51664048985449368) * Polynomial.X ^ 14
  + Polynomial.C (-31562814821685948) * Polynomial.X ^ 13
  + Polynomial.C (-16287770732260644) * Polynomial.X ^ 12
  + Polynomial.C (-7633259760526488) * Polynomial.X ^ 11
  + Polynomial.C (-3665941013247048) * Polynomial.X ^ 10
  + Polynomial.C (-1935184873896414) * Polynomial.X ^ 9
  + Polynomial.C (-1039172953059234) * Polynomial.X ^ 8
  + Polynomial.C (-503267424510456) * Polynomial.X ^ 7
  + Polynomial.C (-205168695801320) * Polynomial.X ^ 6
  + Polynomial.C (-68477656586460) * Polynomial.X ^ 5
  + Polynomial.C (-18448585457988) * Polynomial.X ^ 4
  + Polynomial.C (-3937478511848) * Polynomial.X ^ 3
  + Polynomial.C (-639362209368) * Polynomial.X ^ 2
  + Polynomial.C (-71860491069) * Polynomial.X ^ 1
  + Polynomial.C (-4309377779) * Polynomial.X ^ 0

private lemma eighteenthGapSeventeenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt eighteenthGapSeventeenthNumPoly (eighteenthGapSeventeenthNumPolyDeriv r) r := by
  have h := eighteenthGapSeventeenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => eighteenthGapSeventeenthNumPolynomial.eval x) =
      eighteenthGapSeventeenthNumPoly := by
    funext x
    simp [eighteenthGapSeventeenthNumPolynomial, eighteenthGapSeventeenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [eighteenthGapSeventeenthNumPolynomial, eighteenthGapSeventeenthNumPolyDeriv]; ring

private lemma eighteenth_seventeenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 3618239625 * eighteenthGapSeventeenthNumPoly x)
      (3618239625 * eighteenthGapSeventeenthNumPolyDeriv r) r :=
  (eighteenthGapSeventeenthNumPoly_hasDerivAt r).const_mul 3618239625

private lemma eighteenth_seventeenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 65536 * (1 + x) ^ 18 * (x ^ 2 + x + 1) ^ 16 *
        Real.sqrt (x ^ 2 + x + 1))
      (65536 * ((18 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 16 +
          (1 + r) ^ 18 * (16 * (r ^ 2 + r + 1) ^ 15 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        65536 * ((1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow18 : HasDerivAt (fun x : ℝ => (1 + x) ^ 18)
      (18 * (1 + r) ^ 17) r := by
    convert hone.pow 18 using 1
    norm_num
  have hQ := hasDerivAt_eighteenth_gapRadicand r
  have hQ16 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 16)
      (16 * (r ^ 2 + r + 1) ^ 15 * (2 * r + 1)) r := by
    convert hQ.pow 16 using 1
  have hsqrt := hasDerivAt_eighteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 18 * (x ^ 2 + x + 1) ^ 16)
      (18 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 16 +
        (1 + r) ^ 18 * (16 * (r ^ 2 + r + 1) ^ 15 * (2 * r + 1))) r :=
    hpow18.mul hQ16
  have h := (hprod.const_mul 65536).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit seventeenth-derivative function has the stated eighteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapSeventeenthDeriv
      (middleCubicNormalizedGapEighteenthDeriv r) r := by
  have hN := eighteenth_seventeenthNumerator_hasDerivAt r
  have hD := eighteenth_seventeenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (eighteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (eighteenth_gapRadicand_pos r).ne'
  have hD0 :
      65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapSeventeenthDeriv =
      fun x : ℝ => 3618239625 * eighteenthGapSeventeenthNumPoly x /
        (65536 * (1 + x) ^ 18 * (x ^ 2 + x + 1) ^ 16 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapSeventeenthDeriv eighteenthGapSeventeenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapEighteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (eighteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold eighteenthGapSeventeenthNumPoly eighteenthGapSeventeenthNumPolyDeriv
  ring

/-- The explicit seventeenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapSeventeenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapSeventeenthDeriv r =
      middleCubicNormalizedGapEighteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hr).deriv

/-- The genuine eighteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_eighteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))))))))))))))))
      (middleCubicNormalizedGapEighteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_seventeenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated eighteenth derivative equals the explicit closed form. -/
theorem deriv_eighteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))))))))))))))))) r = middleCubicNormalizedGapEighteenthDeriv r :=
  (hasDerivAt_eighteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma eighteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := eighteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma eighteenth_gapNumerator_pos_of_le_4 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 4) :
    0 < eighteenthGapNumPoly r := by
  have hrep :
      (1180591620717411303424 : ℝ) * eighteenthGapNumPoly r =
        17069564957 * (4 - r) ^ 35
        + 1795323254463 * r * (4 - r) ^ 34
        + 95737052060295 * r ^ 2 * (4 - r) ^ 33
        + 3438854345692485 * r ^ 3 * (4 - r) ^ 32
        + 93235988521474920 * r ^ 4 * (4 - r) ^ 31
        + 2023706958291240696 * r ^ 5 * (4 - r) ^ 30
        + 36335949896887556760 * r ^ 6 * (4 - r) ^ 29
        + 549508562654453659080 * r ^ 7 * (4 - r) ^ 28
        + 7065059520418155107100 * r ^ 8 * (4 - r) ^ 27
        + 77589508898032770593460 * r ^ 9 * (4 - r) ^ 26
        + 730299353226794856845556 * r ^ 10 * (4 - r) ^ 25
        + 5925735604279709431471260 * r ^ 11 * (4 - r) ^ 24
        + 42049712716875959226046200 * r ^ 12 * (4 - r) ^ 23
        + 269583265173584646879849000 * r ^ 13 * (4 - r) ^ 22
        + 1654259713136368886583658440 * r ^ 14 * (4 - r) ^ 21
        + 10347142766805552358376016984 * r ^ 15 * (4 - r) ^ 20
        + 66886253665018557579766496862 * r ^ 16 * (4 - r) ^ 19
        + 424389080686656396432858346890 * r ^ 17 * (4 - r) ^ 18
        + 2471761960533566888190704333850 * r ^ 18 * (4 - r) ^ 17
        + 12625181865617573238094943271150 * r ^ 19 * (4 - r) ^ 16
        + 55178144853241237890164654290200 * r ^ 20 * (4 - r) ^ 15
        + 203415946613440834499454419339400 * r ^ 21 * (4 - r) ^ 14
        + 624938110495085543385487135069800 * r ^ 22 * (4 - r) ^ 13
        + 1575889410060092412061684816563000 * r ^ 23 * (4 - r) ^ 12
        + 3187348159042794829242848595551100 * r ^ 24 * (4 - r) ^ 11
        + 4980258755413877430765972586170324 * r ^ 25 * (4 - r) ^ 10
        + 5663061233191678773283794468664020 * r ^ 26 * (4 - r) ^ 9
        + 4504838008531646720078719720723260 * r ^ 27 * (4 - r) ^ 8
        + 4390778706041937050527262381005320 * r ^ 28 * (4 - r) ^ 7
        + 12441610136121593226467952137393880 * r ^ 29 * (4 - r) ^ 6
        + 32675413318574844635660108641545144 * r ^ 30 * (4 - r) ^ 5
        + 55564728298269604180582337856112680 * r ^ 31 * (4 - r) ^ 4
        + 61882754089391703353654600524948845 * r ^ 32 * (4 - r) ^ 3
        + 44400356923094014838000839961077935 * r ^ 33 * (4 - r) ^ 2
        + 18726336076066743952159977751382295 * r ^ 34 * (4 - r)
        + 3514049306336746321195240179182709 * r ^ 35 := by
    unfold eighteenthGapNumPoly
    ring
  have hL : (0 : ℝ) < 1180591620717411303424 := by norm_num
  have h4 : 0 ≤ (4 : ℝ) - r := by linarith
  have hLM : (0 : ℝ) < (1180591620717411303424 : ℝ) * eighteenthGapNumPoly r := by
    rw [hrep]
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hpos : 0 < eighteenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
  linarith

private lemma eighteenth_gapNumerator_pos_of_le_17 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 17) :
    0 < eighteenthGapNumPoly r := by
  by_cases h4 : r ≤ 4
  · exact eighteenth_gapNumerator_pos_of_le_4 hr h4
  · have h4le : 4 ≤ r := le_of_lt (lt_of_not_ge h4)
    let s : ℝ := r - 4
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have h13s : 0 ≤ 13 - s := by
      dsimp [s]
      linarith
    have hrep :
        (972786042517719014174576083150881262357 : ℝ) * eighteenthGapNumPoly r =
        3514049306336746321195240179182709 * (13 - s) ^ 35
        + 461854242070374097433272048961435505 * s * (13 - s) ^ 34
        + 29440769969723286757013724633806145780 * s ^ 2 * (13 - s) ^ 33
        + 1212513130485834142848159441070955839500 * s ^ 3 * (13 - s) ^ 32
        + 36261976231722046815877923544854347341020 * s ^ 4 * (13 - s) ^ 31
        + 839126687656264103871497052779543587019916 * s ^ 5 * (13 - s) ^ 30
        + 15633909070753030352366756277075482129021640 * s ^ 6 * (13 - s) ^ 29
        + 240933155453002021880879885675772225184645800 * s ^ 7 * (13 - s) ^ 28
        + 3131283938063428399734317212442035602755397390 * s ^ 8 * (13 - s) ^ 27
        + 34817382026066476123077210670585256187216305430 * s ^ 9 * (13 - s) ^ 26
        + 334870945274779495749817532728491906485885563488 * s ^ 10 * (13 - s) ^ 25
        + 2809596121830953849468335591964312037849695353200 * s ^ 11 * (13 - s) ^ 24
        + 20699177452922489772194485576492787001822054426300 * s ^ 12 * (13 - s) ^ 23
        + 134591672719592591541576584042195538649803844425900 * s ^ 13 * (13 - s) ^ 22
        + 775402315962379005575784806511721432213441609143000 * s ^ 14 * (13 - s) ^ 21
        + 3969395262463441479473227829785780856401409433933240 * s ^ 15 * (13 - s) ^ 20
        + 18091172843659293360613139270044764818784270195231525 * s ^ 16 * (13 - s) ^ 19
        + 73495225151047673988258930650268420572058228496625025 * s ^ 17 * (13 - s) ^ 18
        + 266240921044887539355112760827781217165304854905624460 * s ^ 18 * (13 - s) ^ 17
        + 859729880668815825866440222894614622801107015648755364 * s ^ 19 * (13 - s) ^ 16
        + 2471939072226436117928562515157298976869393323097889856 * s ^ 20 * (13 - s) ^ 15
        + 6316376245595485352363729744226921755617724906343270720 * s ^ 21 * (13 - s) ^ 14
        + 14303169820481316118494323214123092589622624514470982400 * s ^ 22 * (13 - s) ^ 13
        + 28593617040000647683818271090331050089888612392535517440 * s ^ 23 * (13 - s) ^ 12
        + 50210540353839618699703868074702426709492894844556002816 * s ^ 24 * (13 - s) ^ 11
        + 76946126916003439796161093243913139249497257338801851904 * s ^ 25 * (13 - s) ^ 10
        + 102049332883517371097032566806544303821262090576457328640 * s ^ 26 * (13 - s) ^ 9
        + 115867395151926951176840848735182740683835885969900943360 * s ^ 27 * (13 - s) ^ 8
        + 111037020965957238319295805276864000701078398957988167680 * s ^ 28 * (13 - s) ^ 7
        + 88113419108487630654596356659286134613673447923090341888 * s ^ 29 * (13 - s) ^ 6
        + 56384764182552123814376732591233820302061932420396941312 * s ^ 30 * (13 - s) ^ 5
        + 27987305944930864137355900971226685129223946902435594240 * s ^ 31 * (13 - s) ^ 4
        + 10132801682609758632562720894507105078687989190379765760 * s ^ 32 * (13 - s) ^ 3
        + 2394803826263554957542341192565349392977920129301544960 * s ^ 33 * (13 - s) ^ 2
        + 285163462102927798863961992216791747445399485330227200 * s ^ 34 * (13 - s)
        + 3476429899277263326251171397183709868628250089226240 * s ^ 35 := by
      dsimp [s]
      unfold eighteenthGapNumPoly
      ring
    have hL : (0 : ℝ) < 972786042517719014174576083150881262357 := by norm_num
    have hLM : (0 : ℝ) < (972786042517719014174576083150881262357 : ℝ) * eighteenthGapNumPoly r := by
      rw [hrep]
      rcases eq_or_lt_of_le hs with h0 | hspos
      · rw [← h0]
        norm_num
      · positivity
    have hpos : 0 < eighteenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
    linarith

private lemma eighteenth_gapNumPolyDeriv_neg_of_ge_17 {r : ℝ} (hr : 17 ≤ r) :
    eighteenthGapNumPolyDeriv r < 0 := by
  let s : ℝ := r - 17
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : -eighteenthGapNumPolyDeriv r =
        300647710720 * s ^ 34
        + 174723564568576 * s ^ 33
        + 49235245928546304 * s ^ 32
        + 8960809794013233152 * s ^ 31
        + 1183767837885744545792 * s ^ 30
        + 120943162283351039016960 * s ^ 29
        + 9942724397762991068545024 * s ^ 28
        + 675648760370014783365185536 * s ^ 27
        + 38689149440993221277715529728 * s ^ 26
        + 1893692075669300315598035877888 * s ^ 25
        + 80091150172331445482255607398400 * s ^ 24
        + 2951405688671958998279596613566464 * s ^ 23
        + 95373940986405710075454205480329216 * s ^ 22
        + 2715945490196940385248289103999029248 * s ^ 21
        + 68407142391209054000970669020459747328 * s ^ 20
        + 1527966751789953948743095544728006836480 * s ^ 19
        + 30317877529615598990849158035837161185380 * s ^ 18
        + 534843265358619528703926845892004686193110 * s ^ 17
        + 8389064707522578306842759613913489763144160 * s ^ 16
        + 116902381097828553343816479942526653491797440 * s ^ 15
        + 1444950341935299613751005035612707203097072640 * s ^ 14
        + 15801662493194061044348449241359489732577837184 * s ^ 13
        + 152344857962556104690783550080449799720210789376 * s ^ 12
        + 1288732167363892110103433788758437831940497568768 * s ^ 11
        + 9506321320128777426508566125965449013209321596928 * s ^ 10
        + 60658593290499109702994868239241897623628371174400 * s ^ 9
        + 331351040344313564421696458837663311648380295839744 * s ^ 8
        + 1528592320261105687402557207053786546114012757508096 * s ^ 7
        + 5848091720969208484861851001292324676540205309493248 * s ^ 6
        + 18096798575559571229983364721075175610801379565928448 * s ^ 5
        + 43695660378641434405496075842496039377165075023134720 * s ^ 4
        + 77896182252608358973667903091241758466208497526374400 * s ^ 3
        + 93301425532387690112927932242471594452135420154347520 * s ^ 2
        + 61920450830367083132697272916938019506885841051320320 * s
        + 12576031971401814034243922562720146311031594785177600 := by
    dsimp [s]
    unfold eighteenthGapNumPolyDeriv
    ring
  have hpos : 0 < -eighteenthGapNumPolyDeriv r := by
    rw [hrep]
    positivity
  linarith

private lemma eighteenth_gapNumPoly_strictAntiOn_Ici_17 :
    StrictAntiOn eighteenthGapNumPoly (Ici (17 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := eighteenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (eighteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (eighteenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 17 < x at hx
    exact eighteenth_gapNumPolyDeriv_neg_of_ge_17 hx.le

private lemma eighteenth_gapNumerator_at_seventeen_pos :
    0 < eighteenthGapNumPoly 17 := by
  unfold eighteenthGapNumPoly
  norm_num

private lemma eighteenth_gapNumerator_at_eighteen_neg :
    eighteenthGapNumPoly 18 < 0 := by
  unfold eighteenthGapNumPoly
  norm_num

private lemma eighteenth_gapNumerator_at_859_50_pos :
    0 < eighteenthGapNumPoly (859 / 50) := by
  unfold eighteenthGapNumPoly
  norm_num

private lemma eighteenth_gapNumerator_at_1719_100_neg :
    eighteenthGapNumPoly (1719 / 100) < 0 := by
  unfold eighteenthGapNumPoly
  norm_num

private lemma eighteenth_gapNumerator_pos_of_le_859_50 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 859 / 50) :
    0 < eighteenthGapNumPoly r := by
  by_cases h17 : r ≤ 17
  · exact eighteenth_gapNumerator_pos_of_le_17 hr h17
  · have h17lt : (17 : ℝ) < r := lt_of_not_ge h17
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hanti := eighteenth_gapNumPoly_strictAntiOn_Ici_17
        h17lt.le (by norm_num : (17 : ℝ) ≤ 859 / 50) hlt
      exact lt_trans eighteenth_gapNumerator_at_859_50_pos hanti
    · rw [heq]
      exact eighteenth_gapNumerator_at_859_50_pos

private lemma eighteenth_gapNumerator_neg_of_ge_18 {r : ℝ} (hr : 18 ≤ r) :
    eighteenthGapNumPoly r < 0 := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hanti := eighteenth_gapNumPoly_strictAntiOn_Ici_17
      (by norm_num : (17 : ℝ) ≤ 18)
      (le_trans (by norm_num : (17 : ℝ) ≤ 18) hr) hlt
    exact lt_trans hanti eighteenth_gapNumerator_at_eighteen_neg
  · rw [← heq]
    exact eighteenth_gapNumerator_at_eighteen_neg

private lemma eighteenth_gapNumerator_neg_of_ge_1719_100 {r : ℝ}
    (hr : 1719 / 100 ≤ r) :
    eighteenthGapNumPoly r < 0 := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hanti := eighteenth_gapNumPoly_strictAntiOn_Ici_17
      (by norm_num : (17 : ℝ) ≤ 1719 / 100)
      (le_trans (by norm_num : (17 : ℝ) ≤ 1719 / 100) hr) hlt
    exact lt_trans hanti eighteenth_gapNumerator_at_1719_100_neg
  · rw [← heq]
    exact eighteenth_gapNumerator_at_1719_100_neg

/-- The eighteenth derivative is strictly positive throughout `[0, 17]`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_pos_of_le_17 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 17) :
    0 < middleCubicNormalizedGapEighteenthDeriv r := by
  have hnum : 0 < eighteenthGapNumPoly r :=
    eighteenth_gapNumerator_pos_of_le_17 hr hrle
  unfold middleCubicNormalizedGapEighteenthDeriv
  change 0 < 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (eighteenthGapDenominator_pos hr)

/-- Refined: the eighteenth derivative is strictly positive throughout `[0, 859/50]`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_pos_of_le_859_50 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 859 / 50) :
    0 < middleCubicNormalizedGapEighteenthDeriv r := by
  have hnum : 0 < eighteenthGapNumPoly r :=
    eighteenth_gapNumerator_pos_of_le_859_50 hr hrle
  unfold middleCubicNormalizedGapEighteenthDeriv
  change 0 < 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (eighteenthGapDenominator_pos hr)

/-- The eighteenth derivative is strictly negative throughout `[18, infinity)`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_18 {r : ℝ}
    (hr : 18 ≤ r) :
    middleCubicNormalizedGapEighteenthDeriv r < 0 := by
  have hnum : eighteenthGapNumPoly r < 0 :=
    eighteenth_gapNumerator_neg_of_ge_18 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapEighteenthDeriv
  change 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (eighteenthGapDenominator_pos hr0)

/-- Refined: the eighteenth derivative is strictly negative throughout `[1719/100, infinity)`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_1719_100 {r : ℝ}
    (hr : 1719 / 100 ≤ r) :
    middleCubicNormalizedGapEighteenthDeriv r < 0 := by
  have hnum : eighteenthGapNumPoly r < 0 :=
    eighteenth_gapNumerator_neg_of_ge_1719_100 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapEighteenthDeriv
  change 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (eighteenthGapDenominator_pos hr0)

private lemma eighteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapEighteenthDeriv r = 0 ↔ eighteenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapEighteenthDeriv at h
    change 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (eighteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapEighteenthDeriv
    change 32564156625 * eighteenthGapNumPoly r /
      (131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_eighteenth_zero_between {a b : ℝ}
    (ha : 17 ≤ a) (hab : a < b)
    (hfa : 0 < eighteenthGapNumPoly a) (hfb : eighteenthGapNumPoly b < 0) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapEighteenthDeriv r = 0 := by
  have hcont : ContinuousOn eighteenthGapNumPoly (Icc a b) := by
    intro x hx
    exact (eighteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (eighteenthGapNumPoly b) (eighteenthGapNumPoly a) :=
    ⟨hfb, hfa⟩
  obtain ⟨x, hxmem, hxval⟩ :=
    intermediate_value_Ioo' hab.le hcont hmem
  have hxN : eighteenthGapNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapEighteenthDeriv x = 0 :=
    (eighteenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : eighteenthGapNumPoly y = 0 :=
    (eighteenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hanti := eighteenth_gapNumPoly_strictAntiOn_Ici_17
  have hxI : x ∈ Ici (17 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (17 : ℝ) := by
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

/-- The eighteenth derivative has exactly one zero in `(17, 18)`. -/
theorem existsUnique_middleCubicNormalizedGapEighteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (17 : ℝ) 18 ∧
      middleCubicNormalizedGapEighteenthDeriv r = 0 :=
  existsUnique_eighteenth_zero_between (by norm_num) (by norm_num)
    eighteenth_gapNumerator_at_seventeen_pos eighteenth_gapNumerator_at_eighteen_neg

/-- The eighteenth derivative has exactly one zero in the tighter fresh
rational bracket `(859/50, 1719/100)`. -/
theorem existsUnique_middleCubicNormalizedGapEighteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((859 / 50 : ℝ)) ((1719 / 100 : ℝ)) ∧
      middleCubicNormalizedGapEighteenthDeriv r = 0 :=
  existsUnique_eighteenth_zero_between (by norm_num) (by norm_num)
    eighteenth_gapNumerator_at_859_50_pos eighteenth_gapNumerator_at_1719_100_neg

/-- The seventeenth derivative is strictly increasing on `[0, 17]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_strictMonoOn_Icc_zero_17 :
    StrictMonoOn middleCubicNormalizedGapSeventeenthDeriv (Icc (0 : ℝ) 17) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapEighteenthDeriv_pos_of_le_17 hx.1.le hx.2.le

/-- Refined: the seventeenth derivative is strictly increasing on `[0, 859/50]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_strictMonoOn_Icc_zero_859_50 :
    StrictMonoOn middleCubicNormalizedGapSeventeenthDeriv (Icc (0 : ℝ) (859 / 50)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapEighteenthDeriv_pos_of_le_859_50 hx.1.le hx.2.le

/-- The seventeenth derivative is strictly decreasing on `[18, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_strictAntiOn_Ici_18 :
    StrictAntiOn middleCubicNormalizedGapSeventeenthDeriv (Ici (18 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (18 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (18 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (18 : ℝ) < x at hx
    exact middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_18 hx.le

/-- Refined: the seventeenth derivative is strictly decreasing on `[1719/100, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_strictAntiOn_Ici_1719_100 :
    StrictAntiOn middleCubicNormalizedGapSeventeenthDeriv (Ici ((1719 / 100 : ℝ))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (1719 / 100 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1719 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1719 / 100 : ℝ) < x at hx
    exact middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_1719_100 hx.le

/-- The sixteenth derivative is convex on `[0, 17]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_convexOn_Icc_zero_17 :
    ConvexOn ℝ (Icc (0 : ℝ) 17) middleCubicNormalizedGapSixteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv)
    (f'' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapEighteenthDeriv_pos_of_le_17 hx.1.le hx.2.le).le

/-- Refined: the sixteenth derivative is convex on `[0, 859/50]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_convexOn_Icc_zero_859_50 :
    ConvexOn ℝ (Icc (0 : ℝ) (859 / 50)) middleCubicNormalizedGapSixteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv)
    (f'' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapEighteenthDeriv_pos_of_le_859_50 hx.1.le hx.2.le).le

/-- The sixteenth derivative is concave on `[18, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_concaveOn_Ici_18 :
    ConcaveOn ℝ (Ici (18 : ℝ)) middleCubicNormalizedGapSixteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv)
    (f'' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (18 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (18 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (18 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (18 : ℝ) < x at hx
    exact (middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_18 hx.le).le

/-- Refined: the sixteenth derivative is concave on `[1719/100, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_concaveOn_Ici_1719_100 :
    ConcaveOn ℝ (Ici ((1719 / 100 : ℝ))) middleCubicNormalizedGapSixteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv)
    (f'' := middleCubicNormalizedGapEighteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (1719 / 100 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1719 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1719 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1719 / 100 : ℝ) < x at hx
    exact (middleCubicNormalizedGapEighteenthDeriv_neg_of_ge_1719_100 hx.le).le

/-- Exact eighteenth derivative at `0`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_zero :
    middleCubicNormalizedGapEighteenthDeriv 0 = 555855986780359390125 / 131072 := by
  unfold middleCubicNormalizedGapEighteenthDeriv
  norm_num

private lemma eighteenth_gapSqrt_twentythree_onehundredtwentieths :
    Real.sqrt ((23 / 120 : ℝ) ^ 2 + 23 / 120 + 1) = 133 / 120 := by
  rw [show (23 / 120 : ℝ) ^ 2 + 23 / 120 + 1 = (133 / 120) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eighteenth derivative at the fresh Eisenstein root ratio `23 / 120`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_twentythree_onehundredtwentieths :
    middleCubicNormalizedGapEighteenthDeriv (23 / 120) =
      23079759858995501212977688411775342165220211806967850156415079578384773151847548566456722417577864724480000000000000000000000 / 145179878041449557528959083936241459198866782933264955184093271823204909265491234936409597450168893288001195903 := by
  unfold middleCubicNormalizedGapEighteenthDeriv
  rw [eighteenth_gapSqrt_twentythree_onehundredtwentieths]
  norm_num

private lemma eighteenth_gapSqrt_onehundredtwenty_twentythirds :
    Real.sqrt ((120 / 23 : ℝ) ^ 2 + 120 / 23 + 1) = 133 / 23 := by
  rw [show (120 / 23 : ℝ) ^ 2 + 120 / 23 + 1 = (133 / 23) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eighteenth derivative at the fresh Eisenstein root ratio `120 / 23`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_onehundredtwenty_twentythirds :
    middleCubicNormalizedGapEighteenthDeriv (120 / 23) =
      83985040613529871590688005155596306745640376195219130427778765909308977163982367846012926434299563356782687786006625 / 19029016974648876404435725049691040540113866972628904205889473324411113867246467145585078756988537181044892749398016 := by
  unfold middleCubicNormalizedGapEighteenthDeriv
  rw [eighteenth_gapSqrt_onehundredtwenty_twentythirds]
  norm_num

private lemma eighteenth_gapSqrt_thirtytwo_onehundredseventyfifths :
    Real.sqrt ((32 / 175 : ℝ) ^ 2 + 32 / 175 + 1) = 193 / 175 := by
  rw [show (32 / 175 : ℝ) ^ 2 + 32 / 175 + 1 = (193 / 175) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eighteenth derivative at the fresh Eisenstein root ratio `32 / 175`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_thirtytwo_onehundredseventyfifths :
    middleCubicNormalizedGapEighteenthDeriv (32 / 175) =
      109087066704286662861023019811822405000088242568271776757795659791873038294144702320895163800924269140239584381697568460367619991302490234375 / 596490487541056483598108304608331604214865107094825401845820135892758955438325997948187734483433094081540416997825777470406656 := by
  unfold middleCubicNormalizedGapEighteenthDeriv
  rw [eighteenth_gapSqrt_thirtytwo_onehundredseventyfifths]
  norm_num

private lemma eighteenth_gapSqrt_onehundredseventyfive_thirtyseconds :
    Real.sqrt ((175 / 32 : ℝ) ^ 2 + 175 / 32 + 1) = 193 / 32 := by
  rw [show (175 / 32 : ℝ) ^ 2 + 175 / 32 + 1 = (193 / 32) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact eighteenth derivative at the fresh Eisenstein root ratio `175 / 32`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_onehundredseventyfive_thirtyseconds :
    middleCubicNormalizedGapEighteenthDeriv (175 / 32) =
      9005209382619840534757767876866818808113584581871566622241822641345594289556473785515544834594375885433041365386657792000 / 4550861263588382595810762822024014314383431298025706496016083800451347011095626815400602222316231491710971199019056529773 := by
  unfold middleCubicNormalizedGapEighteenthDeriv
  rw [eighteenth_gapSqrt_onehundredseventyfive_thirtyseconds]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives

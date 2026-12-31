import Trial.Power.OwnReference.MiddleCubicGapRatioSixteenthDerivatives

/-!
# Seventeenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit seventeenth derivative

`g^(17)(r) = 3618239625 * N(r) / (65536 * (1+r)^18 * (r^2+r+1)^16 * sqrt (r^2+r+1))`,

where `N` is the primitive degree-thirty-three polynomial below. Two Bernstein
certificates show `N < 0` on `[0, 16]`, and a shifted expansion shows that
`N' > 0` on `[16, infinity)`. Exact signs at `1623/100` and `406/25` give the
unique zero bracket `(1623/100, 406/25)`, while `(16, 17)` is a wider unique
zero bracket. The sixteenth derivative is strictly decreasing on the negative
intervals and strictly increasing on the positive intervals, with the
corresponding concavity/convexity refinements for the fifteenth derivative.
Exact values are recorded at zero and at the fresh Eisenstein ratios `21/320`,
`320/21`, `29/195` and `195/29`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives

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

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-- The explicit seventeenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapSeventeenthDeriv (r : ℝ) : ℝ :=
  3618239625 * (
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
    )
    / (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
      Real.sqrt (r ^ 2 + r + 1))

private def seventeenthGapNumPoly (r : ℝ) : ℝ :=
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

private def seventeenthGapNumPolyDeriv (r : ℝ) : ℝ :=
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

private def seventeenthGapSixteenthNumPoly (r : ℝ) : ℝ :=
  - 1073741824 * r ^ 31
  - 2952790016 * r ^ 30
  + 122809221120 * r ^ 29
  + 1648277585920 * r ^ 28
  + 11154206228480 * r ^ 27
  + 49854950670336 * r ^ 26
  + 159886926151680 * r ^ 25
  + 377961642000384 * r ^ 24
  + 650701783400448 * r ^ 23
  + 753605311340544 * r ^ 22
  + 395551500005376 * r ^ 21
  - 394713484638720 * r ^ 20
  - 911621916192000 * r ^ 19
  - 39534173705280 * r ^ 18
  + 2757606733856160 * r ^ 17
  + 6610431674701539 * r ^ 16
  + 9627467722785360 * r ^ 15
  + 10316199302841096 * r ^ 14
  + 8665163435842992 * r ^ 13
  + 5894164069755636 * r ^ 12
  + 3339666841507536 * r ^ 11
  + 1642015983544440 * r ^ 10
  + 746627684141808 * r ^ 9
  + 335001861160626 * r ^ 8
  + 149525400936048 * r ^ 7
  + 62466219114168 * r ^ 6
  + 22664134789008 * r ^ 5
  + 6761886768436 * r ^ 4
  + 1591769939312 * r ^ 3
  + 281318543496 * r ^ 2
  + 33952291376 * r
  + 2171753923

private def seventeenthGapSixteenthNumPolyDeriv (r : ℝ) : ℝ :=
  - 33285996544 * r ^ 30
  - 88583700480 * r ^ 29
  + 3561467412480 * r ^ 28
  + 46151772405760 * r ^ 27
  + 301163568168960 * r ^ 26
  + 1296228717428736 * r ^ 25
  + 3997173153792000 * r ^ 24
  + 9071079408009216 * r ^ 23
  + 14966141018210304 * r ^ 22
  + 16579316849491968 * r ^ 21
  + 8306581500112896 * r ^ 20
  - 7894269692774400 * r ^ 19
  - 17320816407648000 * r ^ 18
  - 711615126695040 * r ^ 17
  + 46879314475554720 * r ^ 16
  + 105766906795224624 * r ^ 15
  + 144412015841780400 * r ^ 14
  + 144426790239775344 * r ^ 13
  + 112647124665958896 * r ^ 12
  + 70729968837067632 * r ^ 11
  + 36736335256582896 * r ^ 10
  + 16420159835444400 * r ^ 9
  + 6719649157276272 * r ^ 8
  + 2680014889285008 * r ^ 7
  + 1046677806552336 * r ^ 6
  + 374797314685008 * r ^ 5
  + 113320673945040 * r ^ 4
  + 27047547073744 * r ^ 3
  + 4775309817936 * r ^ 2
  + 562637086992 * r
  + 33952291376

private lemma seventeenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_seventeenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_seventeenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_seventeenth_gapRadicand r).sqrt
    (seventeenth_gapRadicand_pos r).ne'

private noncomputable def seventeenthGapNumPolynomial : Polynomial ℝ :=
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

private lemma seventeenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt seventeenthGapNumPoly (seventeenthGapNumPolyDeriv r) r := by
  have h := seventeenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => seventeenthGapNumPolynomial.eval x) =
      seventeenthGapNumPoly := by
    funext x
    simp [seventeenthGapNumPolynomial, seventeenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [seventeenthGapNumPolynomial, seventeenthGapNumPolyDeriv]; ring

private noncomputable def seventeenthGapSixteenthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (-1073741824) * Polynomial.X ^ 31
  + Polynomial.C (-2952790016) * Polynomial.X ^ 30
  + Polynomial.C (122809221120) * Polynomial.X ^ 29
  + Polynomial.C (1648277585920) * Polynomial.X ^ 28
  + Polynomial.C (11154206228480) * Polynomial.X ^ 27
  + Polynomial.C (49854950670336) * Polynomial.X ^ 26
  + Polynomial.C (159886926151680) * Polynomial.X ^ 25
  + Polynomial.C (377961642000384) * Polynomial.X ^ 24
  + Polynomial.C (650701783400448) * Polynomial.X ^ 23
  + Polynomial.C (753605311340544) * Polynomial.X ^ 22
  + Polynomial.C (395551500005376) * Polynomial.X ^ 21
  + Polynomial.C (-394713484638720) * Polynomial.X ^ 20
  + Polynomial.C (-911621916192000) * Polynomial.X ^ 19
  + Polynomial.C (-39534173705280) * Polynomial.X ^ 18
  + Polynomial.C (2757606733856160) * Polynomial.X ^ 17
  + Polynomial.C (6610431674701539) * Polynomial.X ^ 16
  + Polynomial.C (9627467722785360) * Polynomial.X ^ 15
  + Polynomial.C (10316199302841096) * Polynomial.X ^ 14
  + Polynomial.C (8665163435842992) * Polynomial.X ^ 13
  + Polynomial.C (5894164069755636) * Polynomial.X ^ 12
  + Polynomial.C (3339666841507536) * Polynomial.X ^ 11
  + Polynomial.C (1642015983544440) * Polynomial.X ^ 10
  + Polynomial.C (746627684141808) * Polynomial.X ^ 9
  + Polynomial.C (335001861160626) * Polynomial.X ^ 8
  + Polynomial.C (149525400936048) * Polynomial.X ^ 7
  + Polynomial.C (62466219114168) * Polynomial.X ^ 6
  + Polynomial.C (22664134789008) * Polynomial.X ^ 5
  + Polynomial.C (6761886768436) * Polynomial.X ^ 4
  + Polynomial.C (1591769939312) * Polynomial.X ^ 3
  + Polynomial.C (281318543496) * Polynomial.X ^ 2
  + Polynomial.C (33952291376) * Polynomial.X ^ 1
  + Polynomial.C (2171753923) * Polynomial.X ^ 0

private lemma seventeenthGapSixteenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt seventeenthGapSixteenthNumPoly (seventeenthGapSixteenthNumPolyDeriv r) r := by
  have h := seventeenthGapSixteenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => seventeenthGapSixteenthNumPolynomial.eval x) =
      seventeenthGapSixteenthNumPoly := by
    funext x
    simp [seventeenthGapSixteenthNumPolynomial, seventeenthGapSixteenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [seventeenthGapSixteenthNumPolynomial, seventeenthGapSixteenthNumPolyDeriv]; ring

private lemma seventeenth_sixteenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 212837625 * seventeenthGapSixteenthNumPoly x)
      (212837625 * seventeenthGapSixteenthNumPolyDeriv r) r :=
  (seventeenthGapSixteenthNumPoly_hasDerivAt r).const_mul 212837625

private lemma seventeenth_sixteenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 32768 * (1 + x) ^ 17 * (x ^ 2 + x + 1) ^ 15 *
        Real.sqrt (x ^ 2 + x + 1))
      (32768 * ((17 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 15 +
          (1 + r) ^ 17 * (15 * (r ^ 2 + r + 1) ^ 14 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        32768 * ((1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow17 : HasDerivAt (fun x : ℝ => (1 + x) ^ 17)
      (17 * (1 + r) ^ 16) r := by
    convert hone.pow 17 using 1
    norm_num
  have hQ := hasDerivAt_seventeenth_gapRadicand r
  have hQ15 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 15)
      (15 * (r ^ 2 + r + 1) ^ 14 * (2 * r + 1)) r := by
    convert hQ.pow 15 using 1
  have hsqrt := hasDerivAt_seventeenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 17 * (x ^ 2 + x + 1) ^ 15)
      (17 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 15 +
        (1 + r) ^ 17 * (15 * (r ^ 2 + r + 1) ^ 14 * (2 * r + 1))) r :=
    hpow17.mul hQ15
  have h := (hprod.const_mul 32768).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit sixteenth-derivative function has the stated seventeenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapSixteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapSixteenthDeriv
      (middleCubicNormalizedGapSeventeenthDeriv r) r := by
  have hN := seventeenth_sixteenthNumerator_hasDerivAt r
  have hD := seventeenth_sixteenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (seventeenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (seventeenth_gapRadicand_pos r).ne'
  have hD0 :
      32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapSixteenthDeriv =
      fun x : ℝ => 212837625 * seventeenthGapSixteenthNumPoly x /
        (32768 * (1 + x) ^ 17 * (x ^ 2 + x + 1) ^ 15 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapSixteenthDeriv seventeenthGapSixteenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapSeventeenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (seventeenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold seventeenthGapSixteenthNumPoly seventeenthGapSixteenthNumPolyDeriv
  ring

/-- The explicit sixteenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapSixteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapSixteenthDeriv r =
      middleCubicNormalizedGapSeventeenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hr).deriv

/-- The genuine seventeenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_seventeenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))))))))
      (middleCubicNormalizedGapSeventeenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_sixteenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated seventeenth derivative equals the explicit closed form. -/
theorem deriv_seventeenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))))))) r = middleCubicNormalizedGapSeventeenthDeriv r :=
  (hasDerivAt_seventeenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma seventeenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := seventeenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma seventeenth_gapNumerator_neg_of_le_4 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 4) :
    seventeenthGapNumPoly r < 0 := by
  have hrep :
      (73786976294838206464 : ℝ) * (-seventeenthGapNumPoly r) =
        4309377779 * (4 - r) ^ 33
        + 429651430983 * r * (4 - r) ^ 32
        + 21703289674032 * r ^ 2 * (4 - r) ^ 31
        + 735205460047920 * r ^ 3 * (4 - r) ^ 30
        + 18641703339216648 * r ^ 4 * (4 - r) ^ 29
        + 374044934172154536 * r ^ 5 * (4 - r) ^ 28
        + 6128886294939414096 * r ^ 6 * (4 - r) ^ 27
        + 83621647529334587088 * r ^ 7 * (4 - r) ^ 26
        + 963816875467537608756 * r ^ 8 * (4 - r) ^ 25
        + 9524072212270867086756 * r ^ 9 * (4 - r) ^ 24
        + 82374143846774085055152 * r ^ 10 * (4 - r) ^ 23
        + 643683226452601222483632 * r ^ 11 * (4 - r) ^ 22
        + 4736976345245440150751736 * r ^ 12 * (4 - r) ^ 21
        + 33987433279886487111891672 * r ^ 13 * (4 - r) ^ 20
        + 238467492468975718861564752 * r ^ 14 * (4 - r) ^ 19
        + 1586133461915522221490022096 * r ^ 15 * (4 - r) ^ 18
        + 9591444340719705438832282770 * r ^ 16 * (4 - r) ^ 17
        + 50988182454861949519247902410 * r ^ 17 * (4 - r) ^ 16
        + 233003872313080302246255263760 * r ^ 18 * (4 - r) ^ 15
        + 901002806205858689235656708880 * r ^ 19 * (4 - r) ^ 14
        + 2906655729102593077589200933560 * r ^ 20 * (4 - r) ^ 13
        + 7691943398577476015851763540760 * r ^ 21 * (4 - r) ^ 12
        + 16311123703249393007829273536880 * r ^ 22 * (4 - r) ^ 11
        + 26824379310134015755601162219760 * r ^ 23 * (4 - r) ^ 10
        + 33228718946798633626497813247860 * r ^ 24 * (4 - r) ^ 9
        + 34786636860469217043609931924836 * r ^ 25 * (4 - r) ^ 8
        + 58056680143406505443646656396304 * r ^ 26 * (4 - r) ^ 7
        + 161858310281073001734815767084560 * r ^ 27 * (4 - r) ^ 6
        + 376911822944934687015834079515336 * r ^ 28 * (4 - r) ^ 5
        + 611085167352333003732638093011944 * r ^ 29 * (4 - r) ^ 4
        + 675412727424128149093540842648816 * r ^ 30 * (4 - r) ^ 3
        + 490164770025222346611231935353200 * r ^ 31 * (4 - r) ^ 2
        + 210876373767016683345095098395219 * r ^ 32 * (4 - r)
        + 40423665947418566401454609531751 * r ^ 33 := by
    unfold seventeenthGapNumPoly
    ring
  have hL : (0 : ℝ) < 73786976294838206464 := by norm_num
  have h4 : 0 ≤ (4 : ℝ) - r := by linarith
  have hLM : (0 : ℝ) < (73786976294838206464 : ℝ) * (-seventeenthGapNumPoly r) := by
    rw [hrep]
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hpos : 0 < -seventeenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
  linarith

private lemma seventeenth_gapNumerator_neg_of_le_16 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 16) :
    seventeenthGapNumPoly r < 0 := by
  by_cases h4 : r ≤ 4
  · exact seventeenth_gapNumerator_neg_of_le_4 hr h4
  · have h4le : 4 ≤ r := le_of_lt (lt_of_not_ge h4)
    let s : ℝ := r - 4
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have h12s : 0 ≤ 12 - s := by
      dsimp [s]
      linarith
    have hrep :
        (410186270246002225336426103593500672 : ℝ) * (-seventeenthGapNumPoly r) =
        40423665947418566401454609531751 * (12 - s) ^ 33
        + 4703294783758200714956723163005475 * s * (12 - s) ^ 32
        + 264934085327484643674473110958647152 * s ^ 2 * (12 - s) ^ 31
        + 9623540403245968172038111509244220400 * s ^ 3 * (12 - s) ^ 30
        + 253319726502287064925892188884915353064 * s ^ 4 * (12 - s) ^ 29
        + 5148237126228923577908280050958934960200 * s ^ 5 * (12 - s) ^ 28
        + 84039699986268155198723825278357410716688 * s ^ 6 * (12 - s) ^ 27
        + 1131858140080032406788801490039900938109200 * s ^ 7 * (12 - s) ^ 26
        + 12820355694658089475902415913930526344558436 * s ^ 8 * (12 - s) ^ 25
        + 123868276597542741080276134045011802839592500 * s ^ 9 * (12 - s) ^ 24
        + 1031858457149939176171556079814719132111367920 * s ^ 10 * (12 - s) ^ 23
        + 7471903100022904710409999934718539452845222000 * s ^ 11 * (12 - s) ^ 22
        + 47326857788828869546440994889652242282431554840 * s ^ 12 * (12 - s) ^ 21
        + 263450358984992769620131858885400680265282163000 * s ^ 13 * (12 - s) ^ 20
        + 1293314812623031800944451902120388921428873156880 * s ^ 14 * (12 - s) ^ 19
        + 5612427652171479162002429292628693482667014090000 * s ^ 15 * (12 - s) ^ 18
        + 21559618234045847181935343524747090448158724190410 * s ^ 16 * (12 - s) ^ 17
        + 73346834572770417051161678355236886862187916086130 * s ^ 17 * (12 - s) ^ 16
        + 220897267420564303582712059126782441309279321000144 * s ^ 18 * (12 - s) ^ 15
        + 588153683831734074132102144791261441853741895376976 * s ^ 19 * (12 - s) ^ 14
        + 1381285149044671214901280353553622249381377236007128 * s ^ 20 * (12 - s) ^ 13
        + 2851663505127132834989968158527149025084675326636152 * s ^ 21 * (12 - s) ^ 12
        + 5151345750823927803038163434676750682483534091192496 * s ^ 22 * (12 - s) ^ 11
        + 8092405841557019753936685282813466277446527315425712 * s ^ 23 * (12 - s) ^ 10
        + 10966558164924173489714674910136801822883331612865444 * s ^ 24 * (12 - s) ^ 9
        + 12685889579486991687605540452989038146603865669238516 * s ^ 25 * (12 - s) ^ 8
        + 12353189141641692194622151003879885501986097295083728 * s ^ 26 * (12 - s) ^ 7
        + 9937640861212305767628464042850454456147761255308112 * s ^ 27 * (12 - s) ^ 6
        + 6433658189919255919073681016796337767721082799165608 * s ^ 28 * (12 - s) ^ 5
        + 3225828470551655153160602975682393152435973240728712 * s ^ 29 * (12 - s) ^ 4
        + 1178931453431603619087086442677211926803009092868656 * s ^ 30 * (12 - s) ^ 3
        + 281659303474983952717869859648503535683880568856624 * s ^ 31 * (12 - s) ^ 2
        + 34259471045754483035872084697777598006110442536007 * s ^ 32 * (12 - s)
        + 553457316756137742448336356610278788532623765187 * s ^ 33 := by
      dsimp [s]
      unfold seventeenthGapNumPoly
      ring
    have hL : (0 : ℝ) < 410186270246002225336426103593500672 := by norm_num
    have hLM : (0 : ℝ) < (410186270246002225336426103593500672 : ℝ) * (-seventeenthGapNumPoly r) := by
      rw [hrep]
      rcases eq_or_lt_of_le hs with h0 | hspos
      · rw [← h0]
        norm_num
      · positivity
    have hpos : 0 < -seventeenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
    linarith

private lemma seventeenth_gapNumerator_at_sixteen_neg :
    seventeenthGapNumPoly 16 < 0 := by
  unfold seventeenthGapNumPoly
  norm_num

private lemma seventeenth_gapNumerator_at_seventeen_pos :
    0 < seventeenthGapNumPoly 17 := by
  unfold seventeenthGapNumPoly
  norm_num

private lemma seventeenth_gapNumerator_at_1623_100_neg :
    seventeenthGapNumPoly (1623 / 100) < 0 := by
  unfold seventeenthGapNumPoly
  norm_num

private lemma seventeenth_gapNumerator_at_406_25_pos :
    0 < seventeenthGapNumPoly (406 / 25) := by
  unfold seventeenthGapNumPoly
  norm_num

private lemma seventeenth_gapNumPolyDeriv_pos_of_ge_16 {r : ℝ} (hr : 16 ≤ r) :
    0 < seventeenthGapNumPolyDeriv r := by
  let s : ℝ := r - 16
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : seventeenthGapNumPolyDeriv r =
        70866960384 * s ^ 32
        + 36490042146816 * s ^ 31
        + 9092069955993600 * s ^ 30
        + 1460044330570874880 * s ^ 29
        + 169793606230474752000 * s ^ 28
        + 15233674225796228579328 * s ^ 27
        + 1096858426245048126406656 * s ^ 26
        + 65095790447297266483986432 * s ^ 25
        + 3245441833689140074070016000 * s ^ 24
        + 137848314464682317213196091392 * s ^ 23
        + 5040958087459377749420332351488 * s ^ 22
        + 159985321339556575192132545380352 * s ^ 21
        + 4433296052665402082118289728423936 * s ^ 20
        + 107745581743493705489176241998970880 * s ^ 19
        + 2303986844537142070290869260405836288 * s ^ 18
        + 43436856379827231050941990262951155008 * s ^ 17
        + 722732770343238436947421715725656947043 * s ^ 16
        + 10613431331734819696574701992660794530512 * s ^ 15
        + 137431501348720585217752400174439562387080 * s ^ 14
        + 1566102144322715430215951723633540207310000 * s ^ 13
        + 15657566036358868427891765194244692282858356 * s ^ 12
        + 136745646521105103682830518868646264038611280 * s ^ 11
        + 1037158127139214493861510853919346202757229688 * s ^ 10
        + 6778914258397562578967894429086455926681997360 * s ^ 9
        + 37796043417822917016322763508941664977172003378 * s ^ 8
        + 177365091257756517323175120596254689491673471984 * s ^ 7
        + 687979006562845658575236289199857928027890144056 * s ^ 6
        + 2151278321135119875483827534262555407863433314704 * s ^ 5
        + 5229963966497726699976602413801199792468339620020 * s ^ 4
        + 9346072917015816906362292044090296805980452456432 * s ^ 3
        + 11146749243367772826089499378481961564929680023112 * s ^ 2
        + 7255809815859983005796045199863227780089281170512 * s
        + 1332948299400161461256415410803199832044488190403 := by
    unfold seventeenthGapNumPolyDeriv
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma seventeenth_gapNumPoly_strictMonoOn_Ici_16 :
    StrictMonoOn seventeenthGapNumPoly (Ici (16 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := seventeenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (seventeenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (seventeenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 16 < x at hx
    exact seventeenth_gapNumPolyDeriv_pos_of_ge_16 hx.le

private lemma seventeenth_gapNumerator_neg_of_le_1623_100 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 1623 / 100) :
    seventeenthGapNumPoly r < 0 := by
  by_cases h16 : r ≤ 16
  · exact seventeenth_gapNumerator_neg_of_le_16 hr h16
  · have h16lt : (16 : ℝ) < r := lt_of_not_ge h16
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hmono := seventeenth_gapNumPoly_strictMonoOn_Ici_16
        h16lt.le (by norm_num : (16 : ℝ) ≤ 1623 / 100) hlt
      exact lt_trans hmono seventeenth_gapNumerator_at_1623_100_neg
    · rw [heq]
      exact seventeenth_gapNumerator_at_1623_100_neg

private lemma seventeenth_gapNumerator_pos_of_ge_17 {r : ℝ} (hr : 17 ≤ r) :
    0 < seventeenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := seventeenth_gapNumPoly_strictMonoOn_Ici_16
      (by norm_num : (16 : ℝ) ≤ 17)
      (le_trans (by norm_num : (16 : ℝ) ≤ 17) hr) hlt
    exact lt_trans seventeenth_gapNumerator_at_seventeen_pos hmono
  · rw [← heq]
    exact seventeenth_gapNumerator_at_seventeen_pos

private lemma seventeenth_gapNumerator_pos_of_ge_406_25 {r : ℝ}
    (hr : 406 / 25 ≤ r) :
    0 < seventeenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := seventeenth_gapNumPoly_strictMonoOn_Ici_16
      (by norm_num : (16 : ℝ) ≤ 406 / 25)
      (le_trans (by norm_num : (16 : ℝ) ≤ 406 / 25) hr) hlt
    exact lt_trans seventeenth_gapNumerator_at_406_25_pos hmono
  · rw [← heq]
    exact seventeenth_gapNumerator_at_406_25_pos

/-- The seventeenth derivative is strictly negative throughout `[0, 16]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_16 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 16) :
    middleCubicNormalizedGapSeventeenthDeriv r < 0 := by
  have hnum : seventeenthGapNumPoly r < 0 :=
    seventeenth_gapNumerator_neg_of_le_16 hr hrle
  unfold middleCubicNormalizedGapSeventeenthDeriv
  change 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (seventeenthGapDenominator_pos hr)

/-- Refined: the seventeenth derivative is strictly negative throughout `[0, 1623/100]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_1623_100 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 1623 / 100) :
    middleCubicNormalizedGapSeventeenthDeriv r < 0 := by
  have hnum : seventeenthGapNumPoly r < 0 :=
    seventeenth_gapNumerator_neg_of_le_1623_100 hr hrle
  unfold middleCubicNormalizedGapSeventeenthDeriv
  change 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (seventeenthGapDenominator_pos hr)

/-- The seventeenth derivative is strictly positive throughout `[406/25, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_406_25 {r : ℝ}
    (hr : 406 / 25 ≤ r) :
    0 < middleCubicNormalizedGapSeventeenthDeriv r := by
  have hnum : 0 < seventeenthGapNumPoly r :=
    seventeenth_gapNumerator_pos_of_ge_406_25 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapSeventeenthDeriv
  change 0 < 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (seventeenthGapDenominator_pos hr0)

/-- The seventeenth derivative is strictly positive throughout `[17, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_17 {r : ℝ}
    (hr : 17 ≤ r) :
    0 < middleCubicNormalizedGapSeventeenthDeriv r := by
  have hnum : 0 < seventeenthGapNumPoly r :=
    seventeenth_gapNumerator_pos_of_ge_17 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapSeventeenthDeriv
  change 0 < 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (seventeenthGapDenominator_pos hr0)

private lemma seventeenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapSeventeenthDeriv r = 0 ↔ seventeenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapSeventeenthDeriv at h
    change 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (seventeenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapSeventeenthDeriv
    change 3618239625 * seventeenthGapNumPoly r /
      (65536 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 16 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_seventeenth_zero_between {a b : ℝ}
    (ha : 16 ≤ a) (hab : a < b)
    (hfa : seventeenthGapNumPoly a < 0) (hfb : 0 < seventeenthGapNumPoly b) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapSeventeenthDeriv r = 0 := by
  have hcont : ContinuousOn seventeenthGapNumPoly (Icc a b) := by
    intro x hx
    exact (seventeenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (seventeenthGapNumPoly a) (seventeenthGapNumPoly b) :=
    ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo hab.le hcont hmem
  have hxN : seventeenthGapNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapSeventeenthDeriv x = 0 :=
    (seventeenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : seventeenthGapNumPoly y = 0 :=
    (seventeenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hmono := seventeenth_gapNumPoly_strictMonoOn_Ici_16
  have hxI : x ∈ Ici (16 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (16 : ℝ) := by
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

/-- The seventeenth derivative has exactly one zero in `(16, 17)`. -/
theorem existsUnique_middleCubicNormalizedGapSeventeenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (16 : ℝ) 17 ∧
      middleCubicNormalizedGapSeventeenthDeriv r = 0 :=
  existsUnique_seventeenth_zero_between (by norm_num) (by norm_num)
    seventeenth_gapNumerator_at_sixteen_neg seventeenth_gapNumerator_at_seventeen_pos

/-- The seventeenth derivative has exactly one zero in the tighter fresh
rational bracket `(1623/100, 406/25)`. -/
theorem existsUnique_middleCubicNormalizedGapSeventeenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((1623 / 100 : ℝ)) ((406 / 25 : ℝ)) ∧
      middleCubicNormalizedGapSeventeenthDeriv r = 0 :=
  existsUnique_seventeenth_zero_between (by norm_num) (by norm_num)
    seventeenth_gapNumerator_at_1623_100_neg seventeenth_gapNumerator_at_406_25_pos

/-- The sixteenth derivative is strictly decreasing on `[0, 16]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_strictAntiOn_Icc_zero_16 :
    StrictAntiOn middleCubicNormalizedGapSixteenthDeriv (Icc (0 : ℝ) 16) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_16 hx.1.le hx.2.le

/-- Refined: the sixteenth derivative is strictly decreasing on `[0, 1623/100]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_strictAntiOn_Icc_zero_1623_100 :
    StrictAntiOn middleCubicNormalizedGapSixteenthDeriv (Icc (0 : ℝ) (1623 / 100)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_1623_100 hx.1.le hx.2.le

/-- The sixteenth derivative is strictly increasing on `[406/25, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_strictMonoOn_Ici_406_25 :
    StrictMonoOn middleCubicNormalizedGapSixteenthDeriv (Ici ((406 / 25 : ℝ))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (406 / 25 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (406 / 25 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (406 / 25 : ℝ) < x at hx
    exact middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_406_25 hx.le

/-- The sixteenth derivative is strictly increasing on `[17, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_strictMonoOn_Ici_17 :
    StrictMonoOn middleCubicNormalizedGapSixteenthDeriv (Ici (17 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (17 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (17 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (17 : ℝ) < x at hx
    exact middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_17 hx.le

/-- The fifteenth derivative is concave on `[0, 16]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_concaveOn_Icc_zero_16 :
    ConcaveOn ℝ (Icc (0 : ℝ) 16) middleCubicNormalizedGapFifteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixteenthDeriv)
    (f'' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_16 hx.1.le hx.2.le).le

/-- Refined: the fifteenth derivative is concave on `[0, 1623/100]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_concaveOn_Icc_zero_1623_100 :
    ConcaveOn ℝ (Icc (0 : ℝ) (1623 / 100)) middleCubicNormalizedGapFifteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixteenthDeriv)
    (f'' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSeventeenthDeriv_neg_of_le_1623_100 hx.1.le hx.2.le).le

/-- The fifteenth derivative is convex on `[406/25, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_convexOn_Ici_406_25 :
    ConvexOn ℝ (Ici ((406 / 25 : ℝ))) middleCubicNormalizedGapFifteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixteenthDeriv)
    (f'' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (406 / 25 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (406 / 25 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (406 / 25 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (406 / 25 : ℝ) < x at hx
    exact (middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_406_25 hx.le).le

/-- The fifteenth derivative is convex on `[17, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_convexOn_Ici_17 :
    ConvexOn ℝ (Ici (17 : ℝ)) middleCubicNormalizedGapFifteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixteenthDeriv)
    (f'' := middleCubicNormalizedGapSeventeenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (17 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (17 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (17 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSixteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (17 : ℝ) < x at hx
    exact (middleCubicNormalizedGapSeventeenthDeriv_pos_of_ge_17 hx.le).le

/-- Exact seventeenth derivative at `0`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_zero :
    middleCubicNormalizedGapSeventeenthDeriv 0 = -15592361439072292875 / 65536 := by
  unfold middleCubicNormalizedGapSeventeenthDeriv
  norm_num

private lemma seventeenth_gapSqrt_twentyone_threehundredtwentieths :
    Real.sqrt ((21 / 320 : ℝ) ^ 2 + 21 / 320 + 1) = 331 / 320 := by
  rw [show (21 / 320 : ℝ) ^ 2 + 21 / 320 + 1 = (331 / 320) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact seventeenth derivative at the fresh Eisenstein root ratio `21 / 320`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_twentyone_threehundredtwentieths :
    middleCubicNormalizedGapSeventeenthDeriv (21 / 320) =
      -3875390309648751153702899932021454133789733479552691361345951494397183489424216427880709179330887560260476549068490801152000000000000000000000 / 50409214638668930977469781220109592665331045716885389737563678213522357933011324511546665213956993337596783765656943199887263801 := by
  unfold middleCubicNormalizedGapSeventeenthDeriv
  rw [seventeenth_gapSqrt_twentyone_threehundredtwentieths]
  norm_num

private lemma seventeenth_gapSqrt_threehundredtwenty_twentyfirsts :
    Real.sqrt ((320 / 21 : ℝ) ^ 2 + 320 / 21 + 1) = 331 / 21 := by
  rw [show (320 / 21 : ℝ) ^ 2 + 320 / 21 + 1 = (331 / 21) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact seventeenth derivative at the fresh Eisenstein root ratio `320 / 21`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_threehundredtwenty_twentyfirsts :
    middleCubicNormalizedGapSeventeenthDeriv (320 / 21) =
      -4725891777791861702405125770129360650094741965025655778198243127993030132519110377522270107572857962758791485024065865454125 / 3303618290559807060539459582041102264915135412101800901840973215401401249497830163188722251461885515372742820866093429547811720462336 := by
  unfold middleCubicNormalizedGapSeventeenthDeriv
  rw [seventeenth_gapSqrt_threehundredtwenty_twentyfirsts]
  norm_num

private lemma seventeenth_gapSqrt_twentynine_onehundredninetyfifths :
    Real.sqrt ((29 / 195 : ℝ) ^ 2 + 29 / 195 + 1) = 211 / 195 := by
  rw [show (29 / 195 : ℝ) ^ 2 + 29 / 195 + 1 = (211 / 195) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact seventeenth derivative at the fresh Eisenstein root ratio `29 / 195`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_twentynine_onehundredninetyfifths :
    middleCubicNormalizedGapSeventeenthDeriv (29 / 195) =
      -632992233157895211831165169546914954338023949052416356889184830367338811505921309021059606448724024693838095187664031982421875 / 31557990724430199564778239393879254111251864371022108763462670011562436788203399300308178237428077755447853973504 := by
  unfold middleCubicNormalizedGapSeventeenthDeriv
  rw [seventeenth_gapSqrt_twentynine_onehundredninetyfifths]
  norm_num

private lemma seventeenth_gapSqrt_onehundredninetyfive_twentyninths :
    Real.sqrt ((195 / 29 : ℝ) ^ 2 + 195 / 29 + 1) = 211 / 29 := by
  rw [show (195 / 29 : ℝ) ^ 2 + 195 / 29 + 1 = (211 / 29) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact seventeenth derivative at the fresh Eisenstein root ratio `195 / 29`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_onehundredninetyfive_twentyninths :
    middleCubicNormalizedGapSeventeenthDeriv (195 / 29) =
      -641051498945781252310754607189222397031548606221207551286990145402918154845530050116069258474098192721981954125 / 31557990724430199564778239393879254111251864371022108763462670011562436788203399300308178237428077755447853973504 := by
  unfold middleCubicNormalizedGapSeventeenthDeriv
  rw [seventeenth_gapSqrt_onehundredninetyfive_twentyninths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives

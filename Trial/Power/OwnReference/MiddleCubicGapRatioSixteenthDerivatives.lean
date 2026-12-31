import Trial.Power.OwnReference.MiddleCubicGapRatioFifteenthDerivatives

/-!
# Sixteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit sixteenth derivative

`g^(16)(r) = 212837625 * N(r) / (32768 * (1+r)^17 * (r^2+r+1)^15 * sqrt (r^2+r+1))`,

where `N` is the primitive degree-thirty-one polynomial below. A two-piece
Bernstein certificate shows `N > 0` on `[0, 15]`, and a shifted expansion shows
that `N' < 0` on `[15, infinity)`; exact pointwise signs at the fresh rational
thresholds `168/11` and `107/7` give the unique zero bracket `(168/11, 107/7)`,
while `(15, 16)` is a wider unique zero bracket. Consequently the fifteenth
derivative is strictly increasing on `[0, 15]` and `[0, 168/11]` and strictly
decreasing on `[107/7, infinity)` and `[16, infinity)`, with convexity of the
fourteenth derivative on `[0, 15]` and `[0, 168/11]` and concavity on
`[107/7, infinity)` and `[16, infinity)`. Exact rational values are recorded at
zero and at the fresh Eisenstein root ratios `13/120`, `120/13`, `25/143` and
`143/25`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives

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

set_option maxHeartbeats 2400000

/-- The explicit sixteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapSixteenthDeriv (r : ℝ) : ℝ :=
  212837625 * (
    -1073741824 * r ^ 31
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
    )
    / (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
      Real.sqrt (r ^ 2 + r + 1))
private def sixteenthGapNumPoly (r : ℝ) : ℝ :=
  -1073741824 * r ^ 31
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
private def sixteenthGapNumPolyDeriv (r : ℝ) : ℝ :=
  -33285996544 * r ^ 30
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
private def sixteenthGapFifteenthNumPoly (r : ℝ) : ℝ :=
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
private def sixteenthGapFifteenthNumPolyDeriv (r : ℝ) : ℝ :=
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

private lemma sixteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_sixteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_sixteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_sixteenth_gapRadicand r).sqrt (sixteenth_gapRadicand_pos r).ne'

private noncomputable def sixteenthGapNumPolynomial : Polynomial ℝ :=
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

private lemma sixteenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt sixteenthGapNumPoly
      (sixteenthGapNumPolyDeriv r) r := by
  have h := sixteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => sixteenthGapNumPolynomial.eval x) =
      sixteenthGapNumPoly := by
    funext x
    simp [sixteenthGapNumPolynomial, sixteenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [sixteenthGapNumPolynomial, sixteenthGapNumPolyDeriv]; ring

private noncomputable def sixteenthGapFifteenthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (33554432) * Polynomial.X ^ 29
  + Polynomial.C (83886080) * Polynomial.X ^ 28
  + Polynomial.C (-3376414720) * Polynomial.X ^ 27
  + Polynomial.C (-42234544128) * Polynomial.X ^ 26
  + Polynomial.C (-266867048448) * Polynomial.X ^ 25
  + Polynomial.C (-1113878298624) * Polynomial.X ^ 24
  + Polynomial.C (-3337994010624) * Polynomial.X ^ 23
  + Polynomial.C (-7394889056256) * Polynomial.X ^ 22
  + Polynomial.C (-12050087402496) * Polynomial.X ^ 21
  + Polynomial.C (-13701239625216) * Polynomial.X ^ 20
  + Polynomial.C (-8917890064512) * Polynomial.X ^ 19
  + Polynomial.C (217695067200) * Polynomial.X ^ 18
  + Polynomial.C (3920934143880) * Polynomial.X ^ 17
  + Polynomial.C (-8567562833532) * Polynomial.X ^ 16
  + Polynomial.C (-37518453609759) * Polynomial.X ^ 15
  + Polynomial.C (-69181190957007) * Polynomial.X ^ 14
  + Polynomial.C (-86026503899331) * Polynomial.X ^ 13
  + Polynomial.C (-80788957501419) * Polynomial.X ^ 12
  + Polynomial.C (-60176209778595) * Polynomial.X ^ 11
  + Polynomial.C (-36676871288931) * Polynomial.X ^ 10
  + Polynomial.C (-18862964214999) * Polynomial.X ^ 9
  + Polynomial.C (-8514219888663) * Polynomial.X ^ 8
  + Polynomial.C (-3524393081997) * Polynomial.X ^ 7
  + Polynomial.C (-1370552176893) * Polynomial.X ^ 6
  + Polynomial.C (-490568633049) * Polynomial.X ^ 5
  + Polynomial.C (-152817037137) * Polynomial.X ^ 4
  + Polynomial.C (-38777287281) * Polynomial.X ^ 3
  + Polynomial.C (-7460891729) * Polynomial.X ^ 2
  + Polynomial.C (-977956565) * Polynomial.X ^ 1
  + Polynomial.C (-67666673) * Polynomial.X ^ 0

private lemma sixteenthGapFifteenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt sixteenthGapFifteenthNumPoly
      (sixteenthGapFifteenthNumPolyDeriv r) r := by
  have h := sixteenthGapFifteenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => sixteenthGapFifteenthNumPolynomial.eval x) =
      sixteenthGapFifteenthNumPoly := by
    funext x
    simp [sixteenthGapFifteenthNumPolynomial, sixteenthGapFifteenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [sixteenthGapFifteenthNumPolynomial, sixteenthGapFifteenthNumPolyDeriv]; ring

private lemma sixteenth_fifteenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 212837625 * sixteenthGapFifteenthNumPoly x)
      (212837625 * sixteenthGapFifteenthNumPolyDeriv r) r :=
  (sixteenthGapFifteenthNumPoly_hasDerivAt r).const_mul 212837625

private lemma sixteenth_fifteenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 16384 * (1 + x) ^ 16 * (x ^ 2 + x + 1) ^ 14 *
        Real.sqrt (x ^ 2 + x + 1))
      (16384 * ((16 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 14 +
          (1 + r) ^ 16 * (14 * (r ^ 2 + r + 1) ^ 13 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        16384 * ((1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow16 : HasDerivAt (fun x : ℝ => (1 + x) ^ 16)
      (16 * (1 + r) ^ 15) r := by
    convert hone.pow 16 using 1
    norm_num
  have hQ := hasDerivAt_sixteenth_gapRadicand r
  have hQ14 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 14)
      (14 * (r ^ 2 + r + 1) ^ 13 * (2 * r + 1)) r := by
    convert hQ.pow 14 using 1
  have hsqrt := hasDerivAt_sixteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 16 * (x ^ 2 + x + 1) ^ 14)
      (16 * (1 + r) ^ 15 * (r ^ 2 + r + 1) ^ 14 +
        (1 + r) ^ 16 * (14 * (r ^ 2 + r + 1) ^ 13 * (2 * r + 1))) r :=
    hpow16.mul hQ14
  have h := (hprod.const_mul 16384).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit fifteenth-derivative function has the stated sixteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapFifteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapFifteenthDeriv
      (middleCubicNormalizedGapSixteenthDeriv r) r := by
  have hN := sixteenth_fifteenthNumerator_hasDerivAt r
  have hD := sixteenth_fifteenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (sixteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (sixteenth_gapRadicand_pos r).ne'
  have hD0 :
      16384 * (1 + r) ^ 16 * (r ^ 2 + r + 1) ^ 14 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapFifteenthDeriv =
      fun x : ℝ => 212837625 * sixteenthGapFifteenthNumPoly x /
        (16384 * (1 + x) ^ 16 * (x ^ 2 + x + 1) ^ 14 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapFifteenthDeriv sixteenthGapFifteenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapSixteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (sixteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold sixteenthGapFifteenthNumPoly sixteenthGapFifteenthNumPolyDeriv
  ring

/-- The explicit fifteenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapFifteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapFifteenthDeriv r =
      middleCubicNormalizedGapSixteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hr).deriv

/-- The genuine sixteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_sixteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))))))
      (middleCubicNormalizedGapSixteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_fifteenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated sixteenth derivative equals the explicit closed form. -/
theorem deriv_sixteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))))))) r = middleCubicNormalizedGapSixteenthDeriv r :=
  (hasDerivAt_sixteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma sixteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := sixteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma sixteenth_gapNumerator_pos_of_le_9 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 9) :
    0 < sixteenthGapNumPoly r := by
  have h9r : 0 ≤ 9 - r := by linarith
  have hrep :
      (381520424476945831628649898809 : ℝ) * sixteenthGapNumPoly r =
        2171753923 * (9 - r) ^ 31
        + 372894993997 * r ^ 1 * (9 - r) ^ 30
        + 32963786268891 * r ^ 2 * (9 - r) ^ 29
        + 1963902799051477 * r ^ 3 * (9 - r) ^ 28
        + 87416339674420831 * r ^ 4 * (9 - r) ^ 27
        + 3066779900920888305 * r ^ 5 * (9 - r) ^ 26
        + 87952615585358504967 * r ^ 6 * (9 - r) ^ 25
        + 2136468072464588085417 * r ^ 7 * (9 - r) ^ 24
        + 45927747613109633607369 * r ^ 8 * (9 - r) ^ 23
        + 918741076756032672632487 * r ^ 9 * (9 - r) ^ 22
        + 17707595815682898350651985 * r ^ 10 * (9 - r) ^ 21
        + 327107240069263466122054719 * r ^ 11 * (9 - r) ^ 20
        + 5573474971345546753420687989 * r ^ 12 * (9 - r) ^ 19
        + 83897578567969115739632125563 * r ^ 13 * (9 - r) ^ 18
        + 1080227094537688151648948522829 * r ^ 14 * (9 - r) ^ 17
        + 11627238499029697828518236916675 * r ^ 15 * (9 - r) ^ 16
        + 102479110221758433725701388584800 * r ^ 16 * (9 - r) ^ 15
        + 719663625250588692870359260116960 * r ^ 17 * (9 - r) ^ 14
        + 3839141713700065412045082403773120 * r ^ 18 * (9 - r) ^ 13
        + 14025676045068556199686511497392960 * r ^ 19 * (9 - r) ^ 12
        + 25846714063763693839593042349593600 * r ^ 20 * (9 - r) ^ 11
        + 11942362360511736350460487087134720 * r ^ 21 * (9 - r) ^ 10
        + 818873647938212042360318512384888320 * r ^ 22 * (9 - r) ^ 9
        + 13234192887440176484062588489742307840 * r ^ 23 * (9 - r) ^ 8
        + 105891636069015256310941419590457630720 * r ^ 24 * (9 - r) ^ 7
        + 555584066928486373424185662692184465408 * r ^ 25 * (9 - r) ^ 6
        + 2068247122404201114341509299528778235904 * r ^ 26 * (9 - r) ^ 5
        + 5540305076374752878723670635035512291328 * r ^ 27 * (9 - r) ^ 4
        + 10418551945580846244286521197985778302976 * r ^ 28 * (9 - r) ^ 3
        + 12823831175238299949131297883789033013248 * r ^ 29 * (9 - r) ^ 2
        + 8777547863871893750402963676914869141504 * r ^ 30 * (9 - r) ^ 1
        + 2028451583680996208457665334892980011008 * r ^ 31
    := by
    unfold sixteenthGapNumPoly
    ring
  have hsum :
      0 < (2171753923 * (9 - r) ^ 31
          + 372894993997 * r ^ 1 * (9 - r) ^ 30
          + 32963786268891 * r ^ 2 * (9 - r) ^ 29
          + 1963902799051477 * r ^ 3 * (9 - r) ^ 28
          + 87416339674420831 * r ^ 4 * (9 - r) ^ 27
          + 3066779900920888305 * r ^ 5 * (9 - r) ^ 26
          + 87952615585358504967 * r ^ 6 * (9 - r) ^ 25
          + 2136468072464588085417 * r ^ 7 * (9 - r) ^ 24
          + 45927747613109633607369 * r ^ 8 * (9 - r) ^ 23
          + 918741076756032672632487 * r ^ 9 * (9 - r) ^ 22
          + 17707595815682898350651985 * r ^ 10 * (9 - r) ^ 21
          + 327107240069263466122054719 * r ^ 11 * (9 - r) ^ 20
          + 5573474971345546753420687989 * r ^ 12 * (9 - r) ^ 19
          + 83897578567969115739632125563 * r ^ 13 * (9 - r) ^ 18
          + 1080227094537688151648948522829 * r ^ 14 * (9 - r) ^ 17
          + 11627238499029697828518236916675 * r ^ 15 * (9 - r) ^ 16
          + 102479110221758433725701388584800 * r ^ 16 * (9 - r) ^ 15
          + 719663625250588692870359260116960 * r ^ 17 * (9 - r) ^ 14
          + 3839141713700065412045082403773120 * r ^ 18 * (9 - r) ^ 13
          + 14025676045068556199686511497392960 * r ^ 19 * (9 - r) ^ 12
          + 25846714063763693839593042349593600 * r ^ 20 * (9 - r) ^ 11
          + 11942362360511736350460487087134720 * r ^ 21 * (9 - r) ^ 10
          + 818873647938212042360318512384888320 * r ^ 22 * (9 - r) ^ 9
          + 13234192887440176484062588489742307840 * r ^ 23 * (9 - r) ^ 8
          + 105891636069015256310941419590457630720 * r ^ 24 * (9 - r) ^ 7
          + 555584066928486373424185662692184465408 * r ^ 25 * (9 - r) ^ 6
          + 2068247122404201114341509299528778235904 * r ^ 26 * (9 - r) ^ 5
          + 5540305076374752878723670635035512291328 * r ^ 27 * (9 - r) ^ 4
          + 10418551945580846244286521197985778302976 * r ^ 28 * (9 - r) ^ 3
          + 12823831175238299949131297883789033013248 * r ^ 29 * (9 - r) ^ 2
          + 8777547863871893750402963676914869141504 * r ^ 30 * (9 - r) ^ 1
          + 2028451583680996208457665334892980011008 * r ^ 31)
    := by
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hL : (0 : ℝ) < 381520424476945831628649898809 := by norm_num
  have hLM : (0 : ℝ) <
      (381520424476945831628649898809 : ℝ) * sixteenthGapNumPoly r := by
    rw [hrep]
    exact hsum
  exact pos_of_mul_pos_right hLM hL.le

private lemma sixteenth_gapNumerator_pos_of_le_15 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 15) :
    0 < sixteenthGapNumPoly r := by
  by_cases h9 : r ≤ 9
  · exact sixteenth_gapNumerator_pos_of_le_9 hr h9
  · have h9le : 9 ≤ r := le_of_lt (lt_of_not_ge h9)
    let s : ℝ := r - 9
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have h6s : 0 ≤ 6 - s := by
      dsimp [s]
      linarith
    have hrep :
        (1326443518324400147398656 : ℝ) * sixteenthGapNumPoly r =
        2028451583680996208457665334892980011008 * (6 - s) ^ 31
        + 98951633247603541603377399851527387807744 * s ^ 1 * (6 - s) ^ 30
        + 2333197847314551777555110622954620890841088 * s ^ 2 * (6 - s) ^ 29
        + 35414038563245171213201041136041055288098816 * s ^ 3 * (6 - s) ^ 28
        + 388773142048314386808376001092671840582565888 * s ^ 4 * (6 - s) ^ 27
        + 3288141006696246555342358440183960761378340864 * s ^ 5 * (6 - s) ^ 26
        + 22285804949487405492395826050365613493470035968 * s ^ 6 * (6 - s) ^ 25
        + 124300868504612913173281702609188653922565816320 * s ^ 7 * (6 - s) ^ 24
        + 581425698022042108616985707987350023792929341440 * s ^ 8 * (6 - s) ^ 23
        + 2312668113010361979465439626599736094738998558720 * s ^ 9 * (6 - s) ^ 22
        + 7903813313262345883078056684792471127500426117120 * s ^ 10 * (6 - s) ^ 21
        + 23391241315108121375301615509015474687038336204800 * s ^ 11 * (6 - s) ^ 20
        + 60296519736569790362898546458983889372854831349760 * s ^ 12 * (6 - s) ^ 19
        + 135953401538401751300510711910066693989805955153920 * s ^ 13 * (6 - s) ^ 18
        + 268905554945491416955911976072375447525083098972160 * s ^ 14 * (6 - s) ^ 17
        + 467368977411266329944885433761841453073280000000000 * s ^ 15 * (6 - s) ^ 16
        + 714222207361224489707162864803321211550195567820800 * s ^ 16 * (6 - s) ^ 15
        + 959227213593207376896658821617254788223123219021824 * s ^ 17 * (6 - s) ^ 14
        + 1130459305705818944833522265107634339731206473515008 * s ^ 18 * (6 - s) ^ 13
        + 1165897804207131882011291594317368692545749824569344 * s ^ 19 * (6 - s) ^ 12
        + 1048092773088187743013512632689173989692329399681024 * s ^ 20 * (6 - s) ^ 11
        + 816715744716056087666440909573996202536422132940800 * s ^ 21 * (6 - s) ^ 10
        + 547594964978991432441165239395006028751329267023872 * s ^ 22 * (6 - s) ^ 9
        + 312831738908593742480203898814125278514272486293504 * s ^ 23 * (6 - s) ^ 8
        + 150307451159068717213262525087860473268003072376832 * s ^ 24 * (6 - s) ^ 7
        + 59686301128751744540029332940361557211946713874432 * s ^ 25 * (6 - s) ^ 6
        + 19120976162131768097167676701977326646290546688000 * s ^ 26 * (6 - s) ^ 5
        + 4773305891924273377813841024979988013904126017536 * s ^ 27 * (6 - s) ^ 4
        + 880601806364833913327957425831612696852726546432 * s ^ 28 * (6 - s) ^ 3
        + 109820074620514584497918406982716750036505460736 * s ^ 29 * (6 - s) ^ 2
        + 7760697417520124252867656024635867709982113792 * s ^ 30 * (6 - s) ^ 1
        + 190145295186038130792589909194706709578252288 * s ^ 31
      := by
      dsimp [s]
      unfold sixteenthGapNumPoly
      ring
    have hsum :
        0 < (2028451583680996208457665334892980011008 * (6 - s) ^ 31
            + 98951633247603541603377399851527387807744 * s ^ 1 * (6 - s) ^ 30
            + 2333197847314551777555110622954620890841088 * s ^ 2 * (6 - s) ^ 29
            + 35414038563245171213201041136041055288098816 * s ^ 3 * (6 - s) ^ 28
            + 388773142048314386808376001092671840582565888 * s ^ 4 * (6 - s) ^ 27
            + 3288141006696246555342358440183960761378340864 * s ^ 5 * (6 - s) ^ 26
            + 22285804949487405492395826050365613493470035968 * s ^ 6 * (6 - s) ^ 25
            + 124300868504612913173281702609188653922565816320 * s ^ 7 * (6 - s) ^ 24
            + 581425698022042108616985707987350023792929341440 * s ^ 8 * (6 - s) ^ 23
            + 2312668113010361979465439626599736094738998558720 * s ^ 9 * (6 - s) ^ 22
            + 7903813313262345883078056684792471127500426117120 * s ^ 10 * (6 - s) ^ 21
            + 23391241315108121375301615509015474687038336204800 * s ^ 11 * (6 - s) ^ 20
            + 60296519736569790362898546458983889372854831349760 * s ^ 12 * (6 - s) ^ 19
            + 135953401538401751300510711910066693989805955153920 * s ^ 13 * (6 - s) ^ 18
            + 268905554945491416955911976072375447525083098972160 * s ^ 14 * (6 - s) ^ 17
            + 467368977411266329944885433761841453073280000000000 * s ^ 15 * (6 - s) ^ 16
            + 714222207361224489707162864803321211550195567820800 * s ^ 16 * (6 - s) ^ 15
            + 959227213593207376896658821617254788223123219021824 * s ^ 17 * (6 - s) ^ 14
            + 1130459305705818944833522265107634339731206473515008 * s ^ 18 * (6 - s) ^ 13
            + 1165897804207131882011291594317368692545749824569344 * s ^ 19 * (6 - s) ^ 12
            + 1048092773088187743013512632689173989692329399681024 * s ^ 20 * (6 - s) ^ 11
            + 816715744716056087666440909573996202536422132940800 * s ^ 21 * (6 - s) ^ 10
            + 547594964978991432441165239395006028751329267023872 * s ^ 22 * (6 - s) ^ 9
            + 312831738908593742480203898814125278514272486293504 * s ^ 23 * (6 - s) ^ 8
            + 150307451159068717213262525087860473268003072376832 * s ^ 24 * (6 - s) ^ 7
            + 59686301128751744540029332940361557211946713874432 * s ^ 25 * (6 - s) ^ 6
            + 19120976162131768097167676701977326646290546688000 * s ^ 26 * (6 - s) ^ 5
            + 4773305891924273377813841024979988013904126017536 * s ^ 27 * (6 - s) ^ 4
            + 880601806364833913327957425831612696852726546432 * s ^ 28 * (6 - s) ^ 3
            + 109820074620514584497918406982716750036505460736 * s ^ 29 * (6 - s) ^ 2
            + 7760697417520124252867656024635867709982113792 * s ^ 30 * (6 - s) ^ 1
            + 190145295186038130792589909194706709578252288 * s ^ 31)
      := by
      rcases eq_or_lt_of_le hs with h0 | hspos
      · rw [← h0]
        norm_num
      · positivity
    have hL : (0 : ℝ) < 1326443518324400147398656 := by norm_num
    have hLM : (0 : ℝ) <
        (1326443518324400147398656 : ℝ) * sixteenthGapNumPoly r := by
      rw [hrep]
      exact hsum
    exact pos_of_mul_pos_right hLM hL.le

private lemma sixteenth_gapNumerator_at_fifteen_pos :
    0 < sixteenthGapNumPoly 15 := by
  unfold sixteenthGapNumPoly
  norm_num

private lemma sixteenth_gapNumerator_at_sixteen_neg :
    sixteenthGapNumPoly 16 < 0 := by
  unfold sixteenthGapNumPoly
  norm_num

private lemma sixteenth_gapNumerator_at_168_11_pos :
    0 < sixteenthGapNumPoly (168 / 11) := by
  unfold sixteenthGapNumPoly
  norm_num

private lemma sixteenth_gapNumerator_at_107_7_neg :
    sixteenthGapNumPoly (107 / 7) < 0 := by
  unfold sixteenthGapNumPoly
  norm_num

private lemma sixteenth_gapNumPolyDeriv_neg_of_ge_15 {r : ℝ} (hr : 15 ≤ r) :
    sixteenthGapNumPolyDeriv r < 0 := by
  let s : ℝ := r - 15
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : -sixteenthGapNumPolyDeriv r =
        33285996544 * s ^ 30
        + 15067282145280 * s ^ 29
        + 3292839354040320 * s ^ 28
        + 462651520597360640 * s ^ 27
        + 46950804379391754240 * s ^ 26
        + 3665432143451457060864 * s ^ 25
        + 228947480059744223232000 * s ^ 24
        + 11747824943903245123190784 * s ^ 23
        + 504575552286932029132210176 * s ^ 22
        + 18390227893841145647880486912 * s ^ 21
        + 574584651964050588053592182784 * s ^ 20
        + 15506381573494844234026919577600 * s ^ 19
        + 363465424683544799638843867488000 * s ^ 18
        + 7428565436255328458985043964135040 * s ^ 17
        + 132714848473058242029706643064480480 * s ^ 16
        + 2075119258854477847456821607402266576 * s ^ 15
        + 28398438283110950710235033798692039200 * s ^ 14
        + 339763550025127012878079164889615798656 * s ^ 13
        + 3545283997098327620130239184212944929024 * s ^ 12
        + 32142397727326445406787593095610352293888 * s ^ 11
        + 251838423247697257126373550147551397556224 * s ^ 10
        + 1692758257798366488771292052759053183795200 * s ^ 9
        + 9665465455240674230395927743450374052937728 * s ^ 8
        + 46267292881995670219863050939217504385892352 * s ^ 7
        + 182373185663344167796010335132139968841908224 * s ^ 6
        + 577316673978878578582793574575864265364733952 * s ^ 5
        + 1415112332502182798036513741630907863122575360 * s ^ 4
        + 2537358618719659168110912439914639718514425856 * s ^ 3
        + 3014165515693383541292532669711426945583939584 * s ^ 2
        + 1921293646865634014975386998934481183837257728 * s
        + 311032211125490366382894806599993285509382144
    := by
    dsimp [s]
    unfold sixteenthGapNumPolyDeriv
    ring
  have hpos : 0 < -sixteenthGapNumPolyDeriv r := by
    rw [hrep]
    positivity
  exact neg_pos.mp hpos

private lemma sixteenth_gapNumPoly_strictAntiOn_Ici_15 :
    StrictAntiOn sixteenthGapNumPoly (Ici (15 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := sixteenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (sixteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (sixteenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (15 : ℝ) < x at hx
    exact sixteenth_gapNumPolyDeriv_neg_of_ge_15 hx.le

private lemma sixteenth_gapNumerator_pos_of_le_168_11 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 168 / 11) :
    0 < sixteenthGapNumPoly r := by
  by_cases h15 : r ≤ 15
  · exact sixteenth_gapNumerator_pos_of_le_15 hr h15
  · have h15lt : (15 : ℝ) < r := lt_of_not_ge h15
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hanti := sixteenth_gapNumPoly_strictAntiOn_Ici_15
        h15lt.le (by norm_num : (15 : ℝ) ≤ 168 / 11) hlt
      exact lt_trans sixteenth_gapNumerator_at_168_11_pos hanti
    · rw [heq]
      exact sixteenth_gapNumerator_at_168_11_pos

private lemma sixteenth_gapNumerator_neg_of_ge_107_7 {r : ℝ}
    (hr : 107 / 7 ≤ r) :
    sixteenthGapNumPoly r < 0 := by
  have hr15 : (15 : ℝ) ≤ r := le_trans (by norm_num) hr
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hanti := sixteenth_gapNumPoly_strictAntiOn_Ici_15
      (by norm_num : (15 : ℝ) ≤ 107 / 7) hr15 hlt
    exact lt_trans hanti sixteenth_gapNumerator_at_107_7_neg
  · rw [← heq]
    exact sixteenth_gapNumerator_at_107_7_neg

private lemma sixteenth_gapNumerator_neg_of_ge_16 {r : ℝ} (hr : 16 ≤ r) :
    sixteenthGapNumPoly r < 0 :=
  sixteenth_gapNumerator_neg_of_ge_107_7
    (le_trans (by norm_num : (107 / 7 : ℝ) ≤ 16) hr)

/-- The sixteenth derivative is strictly positive throughout `[0, 15]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_pos_of_le_15 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 15) :
    0 < middleCubicNormalizedGapSixteenthDeriv r := by
  have hnum : 0 < sixteenthGapNumPoly r :=
    sixteenth_gapNumerator_pos_of_le_15 hr hrle
  unfold middleCubicNormalizedGapSixteenthDeriv
  change 0 < 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (sixteenthGapDenominator_pos hr)

/-- Refined: the sixteenth derivative is strictly positive throughout `[0, 168/11]`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_pos_of_le_168_11 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 168 / 11) :
    0 < middleCubicNormalizedGapSixteenthDeriv r := by
  have hnum : 0 < sixteenthGapNumPoly r :=
    sixteenth_gapNumerator_pos_of_le_168_11 hr hrle
  unfold middleCubicNormalizedGapSixteenthDeriv
  change 0 < 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (sixteenthGapDenominator_pos hr)

/-- The sixteenth derivative is strictly negative throughout `[107/7, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_107_7 {r : ℝ}
    (hr : 107 / 7 ≤ r) :
    middleCubicNormalizedGapSixteenthDeriv r < 0 := by
  have hnum : sixteenthGapNumPoly r < 0 :=
    sixteenth_gapNumerator_neg_of_ge_107_7 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapSixteenthDeriv
  change 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (sixteenthGapDenominator_pos hr0)

/-- The sixteenth derivative is strictly negative throughout `[16, infinity)`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_16 {r : ℝ}
    (hr : 16 ≤ r) :
    middleCubicNormalizedGapSixteenthDeriv r < 0 := by
  have hnum : sixteenthGapNumPoly r < 0 :=
    sixteenth_gapNumerator_neg_of_ge_16 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapSixteenthDeriv
  change 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (sixteenthGapDenominator_pos hr0)

private lemma sixteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapSixteenthDeriv r = 0 ↔ sixteenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapSixteenthDeriv at h
    change 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (sixteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapSixteenthDeriv
    change 212837625 * sixteenthGapNumPoly r /
      (32768 * (1 + r) ^ 17 * (r ^ 2 + r + 1) ^ 15 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_sixteenth_zero_between {a b : ℝ}
    (ha : 15 ≤ a) (hab : a < b)
    (hfa : 0 < sixteenthGapNumPoly a) (hfb : sixteenthGapNumPoly b < 0) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapSixteenthDeriv r = 0 := by
  have hcont : ContinuousOn sixteenthGapNumPoly (Icc a b) := by
    intro x hx
    exact (sixteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (sixteenthGapNumPoly b) (sixteenthGapNumPoly a) :=
    ⟨hfb, hfa⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo' hab.le hcont hmem
  have hxN : sixteenthGapNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapSixteenthDeriv x = 0 :=
    (sixteenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : sixteenthGapNumPoly y = 0 :=
    (sixteenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hanti := sixteenth_gapNumPoly_strictAntiOn_Ici_15
  have hxI : x ∈ Ici (15 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (15 : ℝ) := by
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

/-- The sixteenth derivative has exactly one zero in `(15, 16)`. -/
theorem existsUnique_middleCubicNormalizedGapSixteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (15 : ℝ) 16 ∧
      middleCubicNormalizedGapSixteenthDeriv r = 0 :=
  existsUnique_sixteenth_zero_between (by norm_num) (by norm_num)
    sixteenth_gapNumerator_at_fifteen_pos sixteenth_gapNumerator_at_sixteen_neg

/-- The sixteenth derivative has exactly one zero in the tighter fresh
rational bracket `(168/11, 107/7)`. -/
theorem existsUnique_middleCubicNormalizedGapSixteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((168 / 11 : ℝ)) ((107 / 7 : ℝ)) ∧
      middleCubicNormalizedGapSixteenthDeriv r = 0 :=
  existsUnique_sixteenth_zero_between (by norm_num) (by norm_num)
    sixteenth_gapNumerator_at_168_11_pos sixteenth_gapNumerator_at_107_7_neg

/-- The fifteenth derivative is strictly increasing on `[0, 15]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_strictMonoOn_Icc_zero_15 :
    StrictMonoOn middleCubicNormalizedGapFifteenthDeriv (Icc (0 : ℝ) 15) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSixteenthDeriv_pos_of_le_15 hx.1.le hx.2.le

/-- Refined: the fifteenth derivative is strictly increasing on `[0, 168/11]`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_strictMonoOn_Icc_zero_168_11 :
    StrictMonoOn middleCubicNormalizedGapFifteenthDeriv (Icc (0 : ℝ) (168 / 11)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSixteenthDeriv_pos_of_le_168_11 hx.1.le hx.2.le

/-- The fifteenth derivative is strictly decreasing on `[107/7, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_strictAntiOn_Ici_107_7 :
    StrictAntiOn middleCubicNormalizedGapFifteenthDeriv (Ici ((107 / 7 : ℝ))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (107 / 7 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (107 / 7 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (107 / 7 : ℝ) < x at hx
    exact middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_107_7 hx.le

/-- The fifteenth derivative is strictly decreasing on `[16, infinity)`. -/
theorem middleCubicNormalizedGapFifteenthDeriv_strictAntiOn_Ici_16 :
    StrictAntiOn middleCubicNormalizedGapFifteenthDeriv (Ici (16 : ℝ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (16 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (16 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (16 : ℝ) < x at hx
    exact middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_16 hx.le

/-- The fourteenth derivative is convex on `[0, 15]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_convexOn_Icc_zero_15 :
    ConvexOn ℝ (Icc (0 : ℝ) 15) middleCubicNormalizedGapFourteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifteenthDeriv)
    (f'' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSixteenthDeriv_pos_of_le_15 hx.1.le hx.2.le).le

/-- Refined: the fourteenth derivative is convex on `[0, 168/11]`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_convexOn_Icc_zero_168_11 :
    ConvexOn ℝ (Icc (0 : ℝ) (168 / 11)) middleCubicNormalizedGapFourteenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifteenthDeriv)
    (f'' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSixteenthDeriv_pos_of_le_168_11 hx.1.le hx.2.le).le

/-- The fourteenth derivative is concave on `[107/7, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_concaveOn_Ici_107_7 :
    ConcaveOn ℝ (Ici ((107 / 7 : ℝ))) middleCubicNormalizedGapFourteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifteenthDeriv)
    (f'' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (107 / 7 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (107 / 7 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (107 / 7 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (107 / 7 : ℝ) < x at hx
    exact (middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_107_7 hx.le).le

/-- The fourteenth derivative is concave on `[16, infinity)`. -/
theorem middleCubicNormalizedGapFourteenthDeriv_concaveOn_Ici_16 :
    ConcaveOn ℝ (Ici (16 : ℝ)) middleCubicNormalizedGapFourteenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifteenthDeriv)
    (f'' := middleCubicNormalizedGapSixteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (16 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (16 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFourteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (16 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapFifteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (16 : ℝ) < x at hx
    exact (middleCubicNormalizedGapSixteenthDeriv_neg_of_ge_16 hx.le).le

/-- Exact sixteenth derivative at `0`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_zero :
    middleCubicNormalizedGapSixteenthDeriv 0 = 462230947055752875 / 32768 := by
  unfold middleCubicNormalizedGapSixteenthDeriv
  norm_num

private lemma sixteenth_gapSqrt_thirteen_onehundredtwentieths :
    Real.sqrt ((13 / 120 : ℝ) ^ 2 + 13 / 120 + 1) = 127 / 120 := by
  rw [show (13 / 120 : ℝ) ^ 2 + 13 / 120 + 1 = (127 / 120) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact sixteenth derivative at the fresh Eisenstein root ratio `13 / 120`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_thirteen_onehundredtwentieths :
    middleCubicNormalizedGapSixteenthDeriv (13 / 120) =
      10538894302811012356114359347112777287739536217974529341909747120528027400519039096027768422400000000000000000000 / 4297314769666572843594449352101912912369532237480986596262486779698325901667408323535798544701500971 := by
  unfold middleCubicNormalizedGapSixteenthDeriv
  rw [sixteenth_gapSqrt_thirteen_onehundredtwentieths]
  norm_num

private lemma sixteenth_gapSqrt_onehundredtwenty_thirteenths :
    Real.sqrt ((120 / 13 : ℝ) ^ 2 + 120 / 13 + 1) = 127 / 13 := by
  rw [show (120 / 13 : ℝ) ^ 2 + 120 / 13 + 1 = (127 / 13) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact sixteenth derivative at the fresh Eisenstein root ratio `120 / 13`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_onehundredtwenty_thirteenths :
    middleCubicNormalizedGapSixteenthDeriv (120 / 13) =
      5096984553447072132987324585461961584783968570525663236488353308578733808330529133630049216956790875 / 140814410372434258938902916369675482312524832357776968786329166797154743145837635945621046712778783817728 := by
  unfold middleCubicNormalizedGapSixteenthDeriv
  rw [sixteenth_gapSqrt_onehundredtwenty_thirteenths]
  norm_num

private lemma sixteenth_gapSqrt_twentyfive_onehundredfortythirds :
    Real.sqrt ((25 / 143 : ℝ) ^ 2 + 25 / 143 + 1) = 157 / 143 := by
  rw [show (25 / 143 : ℝ) ^ 2 + 25 / 143 + 1 = (157 / 143) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact sixteenth derivative at the fresh Eisenstein root ratio `25 / 143`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_twentyfive_onehundredfortythirds :
    middleCubicNormalizedGapSixteenthDeriv (25 / 143) =
      9096168485845292326683329035748575569777657552810063988756553522887207158115731768490401515385434389173805375 / 10253325149586638295897196925147259746524137978101721786163629579310290942347245066654556526477312 := by
  unfold middleCubicNormalizedGapSixteenthDeriv
  rw [sixteenth_gapSqrt_twentyfive_onehundredfortythirds]
  norm_num

private lemma sixteenth_gapSqrt_onehundredfortythree_twentyfifths :
    Real.sqrt ((143 / 25 : ℝ) ^ 2 + 143 / 25 + 1) = 157 / 25 := by
  rw [show (143 / 25 : ℝ) ^ 2 + 143 / 25 + 1 = (157 / 25) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact sixteenth derivative at the fresh Eisenstein root ratio `143 / 25`. -/
theorem middleCubicNormalizedGapSixteenthDeriv_onehundredfortythree_twentyfifths :
    middleCubicNormalizedGapSixteenthDeriv (143 / 25) =
      1161668291532075103505329572695179379292931568793872443645044982108242911635898053646087646484375 / 10253325149586638295897196925147259746524137978101721786163629579310290942347245066654556526477312 := by
  unfold middleCubicNormalizedGapSixteenthDeriv
  rw [sixteenth_gapSqrt_onehundredfortythree_twentyfifths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives

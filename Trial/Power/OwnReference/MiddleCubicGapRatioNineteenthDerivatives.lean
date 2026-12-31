import Trial.Power.OwnReference.MiddleCubicGapRatioEighteenthDerivatives

/-!
# Nineteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit nineteenth derivative

`g^(19)(r) = 618718975875 * N(r) / (262144 * (1+r)^20 * (r^2+r+1)^18 * sqrt (r^2+r+1))`,

where `N` is the primitive degree-thirty-seven polynomial below. Two Bernstein
certificates show `N < 0` on `[0, 18]`, and a shifted expansion shows that
`N' > 0` on `[18, infinity)`. Exact signs at `453/25` and `1813/100` give the
unique zero bracket `(453/25, 1813/100)`, while `(18, 19)` is a wider unique
zero bracket. The eighteenth derivative is strictly decreasing on the negative
intervals and strictly increasing on the positive intervals, with the
corresponding concavity/convexity refinements for the seventeenth derivative.
Exact values are recorded at zero and at the fresh Eisenstein ratios `160/87`,
`87/160`, `168/85` and `85/168`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNineteenthDerivatives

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
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives

set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

/-- The explicit nineteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapNineteenthDeriv (r : ℝ) : ℝ :=
  618718975875 * (
    17179869184 * r ^ 37
    + 60129542144 * r ^ 36
    - 2763811454976 * r ^ 35
    - 44678397296640 * r ^ 34
    - 362379812536320 * r ^ 33
    - 1939970960916480 * r ^ 32
    - 7436538237419520 * r ^ 31
    - 20840625419059200 * r ^ 30
    - 41339020498698240 * r ^ 29
    - 48681482896015360 * r ^ 28
    + 6395851924701184 * r ^ 27
    + 169052653350027264 * r ^ 26
    + 379200559946317824 * r ^ 25
    + 366896859305779200 * r ^ 24
    - 290238146179307520 * r ^ 23
    - 1849419151426040064 * r ^ 22
    - 4018186268868445224 * r ^ 21
    - 5921483127119807244 * r ^ 20
    - 6615566692169968725 * r ^ 19
    - 5779072707120567705 * r ^ 18
    - 3944949672094143051 * r ^ 17
    - 2057409159743194851 * r ^ 16
    - 796888616946109716 * r ^ 15
    - 265662810417526500 * r ^ 14
    - 173306156615601420 * r ^ 13
    - 198372340541381988 * r ^ 12
    - 186966324004643958 * r ^ 11
    - 131969284306589998 * r ^ 10
    - 72516164373444890 * r ^ 9
    - 32142179524567770 * r ^ 8
    - 11796520905185604 * r ^ 7
    - 3656592280224084 * r ^ 6
    - 969101473823604 * r ^ 5
    - 219180068641560 * r ^ 4
    - 41234760803805 * r ^ 3
    - 6080428005633 * r ^ 2
    - 625863734003 * r
    - 34059684283
    )
    / (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
      Real.sqrt (r ^ 2 + r + 1))

private def nineteenthGapNumPoly (r : ℝ) : ℝ :=
  17179869184 * r ^ 37
  + 60129542144 * r ^ 36
  - 2763811454976 * r ^ 35
  - 44678397296640 * r ^ 34
  - 362379812536320 * r ^ 33
  - 1939970960916480 * r ^ 32
  - 7436538237419520 * r ^ 31
  - 20840625419059200 * r ^ 30
  - 41339020498698240 * r ^ 29
  - 48681482896015360 * r ^ 28
  + 6395851924701184 * r ^ 27
  + 169052653350027264 * r ^ 26
  + 379200559946317824 * r ^ 25
  + 366896859305779200 * r ^ 24
  - 290238146179307520 * r ^ 23
  - 1849419151426040064 * r ^ 22
  - 4018186268868445224 * r ^ 21
  - 5921483127119807244 * r ^ 20
  - 6615566692169968725 * r ^ 19
  - 5779072707120567705 * r ^ 18
  - 3944949672094143051 * r ^ 17
  - 2057409159743194851 * r ^ 16
  - 796888616946109716 * r ^ 15
  - 265662810417526500 * r ^ 14
  - 173306156615601420 * r ^ 13
  - 198372340541381988 * r ^ 12
  - 186966324004643958 * r ^ 11
  - 131969284306589998 * r ^ 10
  - 72516164373444890 * r ^ 9
  - 32142179524567770 * r ^ 8
  - 11796520905185604 * r ^ 7
  - 3656592280224084 * r ^ 6
  - 969101473823604 * r ^ 5
  - 219180068641560 * r ^ 4
  - 41234760803805 * r ^ 3
  - 6080428005633 * r ^ 2
  - 625863734003 * r
  - 34059684283

private def nineteenthGapNumPolyDeriv (r : ℝ) : ℝ :=
  635655159808 * r ^ 36
  + 2164663517184 * r ^ 35
  - 96733400924160 * r ^ 34
  - 1519065508085760 * r ^ 33
  - 11958533813698560 * r ^ 32
  - 62079070749327360 * r ^ 31
  - 230532685360005120 * r ^ 30
  - 625218762571776000 * r ^ 29
  - 1198831594462248960 * r ^ 28
  - 1363081521088430080 * r ^ 27
  + 172688001966931968 * r ^ 26
  + 4395368987100708864 * r ^ 25
  + 9480013998657945600 * r ^ 24
  + 8805524623338700800 * r ^ 23
  - 6675477362124072960 * r ^ 22
  - 40687221331372881408 * r ^ 21
  - 84381911646237349704 * r ^ 20
  - 118429662542396144880 * r ^ 19
  - 125695767151229405775 * r ^ 18
  - 104023308728170218690 * r ^ 17
  - 67064144425600431867 * r ^ 16
  - 32918546555891117616 * r ^ 15
  - 11953329254191645740 * r ^ 14
  - 3719279345845371000 * r ^ 13
  - 2252980036002818460 * r ^ 12
  - 2380468086496583856 * r ^ 11
  - 2056629564051083538 * r ^ 10
  - 1319692843065899980 * r ^ 9
  - 652645479361004010 * r ^ 8
  - 257137436196542160 * r ^ 7
  - 82575646336299228 * r ^ 6
  - 21939553681344504 * r ^ 5
  - 4845507369118020 * r ^ 4
  - 876720274566240 * r ^ 3
  - 123704282411415 * r ^ 2
  - 12160856011266 * r
  - 625863734003

private def nineteenthGapEighteenthNumPoly (r : ℝ) : ℝ :=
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

private def nineteenthGapEighteenthNumPolyDeriv (r : ℝ) : ℝ :=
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

private lemma nineteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_nineteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_nineteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_nineteenth_gapRadicand r).sqrt
    (nineteenth_gapRadicand_pos r).ne'

private noncomputable def nineteenthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (17179869184) * Polynomial.X ^ 37
  + Polynomial.C (60129542144) * Polynomial.X ^ 36
  + Polynomial.C (-2763811454976) * Polynomial.X ^ 35
  + Polynomial.C (-44678397296640) * Polynomial.X ^ 34
  + Polynomial.C (-362379812536320) * Polynomial.X ^ 33
  + Polynomial.C (-1939970960916480) * Polynomial.X ^ 32
  + Polynomial.C (-7436538237419520) * Polynomial.X ^ 31
  + Polynomial.C (-20840625419059200) * Polynomial.X ^ 30
  + Polynomial.C (-41339020498698240) * Polynomial.X ^ 29
  + Polynomial.C (-48681482896015360) * Polynomial.X ^ 28
  + Polynomial.C (6395851924701184) * Polynomial.X ^ 27
  + Polynomial.C (169052653350027264) * Polynomial.X ^ 26
  + Polynomial.C (379200559946317824) * Polynomial.X ^ 25
  + Polynomial.C (366896859305779200) * Polynomial.X ^ 24
  + Polynomial.C (-290238146179307520) * Polynomial.X ^ 23
  + Polynomial.C (-1849419151426040064) * Polynomial.X ^ 22
  + Polynomial.C (-4018186268868445224) * Polynomial.X ^ 21
  + Polynomial.C (-5921483127119807244) * Polynomial.X ^ 20
  + Polynomial.C (-6615566692169968725) * Polynomial.X ^ 19
  + Polynomial.C (-5779072707120567705) * Polynomial.X ^ 18
  + Polynomial.C (-3944949672094143051) * Polynomial.X ^ 17
  + Polynomial.C (-2057409159743194851) * Polynomial.X ^ 16
  + Polynomial.C (-796888616946109716) * Polynomial.X ^ 15
  + Polynomial.C (-265662810417526500) * Polynomial.X ^ 14
  + Polynomial.C (-173306156615601420) * Polynomial.X ^ 13
  + Polynomial.C (-198372340541381988) * Polynomial.X ^ 12
  + Polynomial.C (-186966324004643958) * Polynomial.X ^ 11
  + Polynomial.C (-131969284306589998) * Polynomial.X ^ 10
  + Polynomial.C (-72516164373444890) * Polynomial.X ^ 9
  + Polynomial.C (-32142179524567770) * Polynomial.X ^ 8
  + Polynomial.C (-11796520905185604) * Polynomial.X ^ 7
  + Polynomial.C (-3656592280224084) * Polynomial.X ^ 6
  + Polynomial.C (-969101473823604) * Polynomial.X ^ 5
  + Polynomial.C (-219180068641560) * Polynomial.X ^ 4
  + Polynomial.C (-41234760803805) * Polynomial.X ^ 3
  + Polynomial.C (-6080428005633) * Polynomial.X ^ 2
  + Polynomial.C (-625863734003) * Polynomial.X ^ 1
  + Polynomial.C (-34059684283) * Polynomial.X ^ 0

private lemma nineteenthGapNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt nineteenthGapNumPoly (nineteenthGapNumPolyDeriv r) r := by
  have h := nineteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => nineteenthGapNumPolynomial.eval x) =
      nineteenthGapNumPoly := by
    funext x
    simp [nineteenthGapNumPolynomial, nineteenthGapNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [nineteenthGapNumPolynomial, nineteenthGapNumPolyDeriv]; ring


private noncomputable def nineteenthGapEighteenthNumPolynomial : Polynomial ℝ :=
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

private lemma nineteenthGapEighteenthNumPoly_hasDerivAt (r : ℝ) :
    HasDerivAt nineteenthGapEighteenthNumPoly (nineteenthGapEighteenthNumPolyDeriv r) r := by
  have h := nineteenthGapEighteenthNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => nineteenthGapEighteenthNumPolynomial.eval x) =
      nineteenthGapEighteenthNumPoly := by
    funext x
    simp [nineteenthGapEighteenthNumPolynomial, nineteenthGapEighteenthNumPoly]; ring
  rw [hfun] at h
  convert h using 1
  simp [nineteenthGapEighteenthNumPolynomial, nineteenthGapEighteenthNumPolyDeriv]; ring


private lemma nineteenth_eighteenthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 32564156625 * nineteenthGapEighteenthNumPoly x)
      (32564156625 * nineteenthGapEighteenthNumPolyDeriv r) r :=
  (nineteenthGapEighteenthNumPoly_hasDerivAt r).const_mul 32564156625

private lemma nineteenth_eighteenthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 131072 * (1 + x) ^ 19 * (x ^ 2 + x + 1) ^ 17 *
        Real.sqrt (x ^ 2 + x + 1))
      (131072 * ((19 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 17 +
          (1 + r) ^ 19 * (17 * (r ^ 2 + r + 1) ^ 16 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        131072 * ((1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow19 : HasDerivAt (fun x : ℝ => (1 + x) ^ 19)
      (19 * (1 + r) ^ 18) r := by
    convert hone.pow 19 using 1
    norm_num
  have hQ := hasDerivAt_nineteenth_gapRadicand r
  have hQ17 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 17)
      (17 * (r ^ 2 + r + 1) ^ 16 * (2 * r + 1)) r := by
    convert hQ.pow 17 using 1
  have hsqrt := hasDerivAt_nineteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 19 * (x ^ 2 + x + 1) ^ 17)
      (19 * (1 + r) ^ 18 * (r ^ 2 + r + 1) ^ 17 +
        (1 + r) ^ 19 * (17 * (r ^ 2 + r + 1) ^ 16 * (2 * r + 1))) r :=
    hpow19.mul hQ17
  have h := (hprod.const_mul 131072).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit eighteenth-derivative function has the stated nineteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapEighteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapEighteenthDeriv
      (middleCubicNormalizedGapNineteenthDeriv r) r := by
  have hN := nineteenth_eighteenthNumerator_hasDerivAt r
  have hD := nineteenth_eighteenthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (nineteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hQne : r ^ 2 + r + 1 ≠ 0 := (nineteenth_gapRadicand_pos r).ne'
  have hD0 :
      131072 * (1 + r) ^ 19 * (r ^ 2 + r + 1) ^ 17 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hfun : middleCubicNormalizedGapEighteenthDeriv =
      fun x : ℝ => 32564156625 * nineteenthGapEighteenthNumPoly x /
        (131072 * (1 + x) ^ 19 * (x ^ 2 + x + 1) ^ 17 *
          Real.sqrt (x ^ 2 + x + 1)) := by
    funext x
    unfold middleCubicNormalizedGapEighteenthDeriv nineteenthGapEighteenthNumPoly
    rfl
  rw [hfun]
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapNineteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (nineteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r, hQne, hD0]
  ring_nf at hs2 ⊢
  rw [hs2]
  unfold nineteenthGapEighteenthNumPoly nineteenthGapEighteenthNumPolyDeriv
  ring

/-- The explicit eighteenth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapEighteenthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapEighteenthDeriv r =
      middleCubicNormalizedGapNineteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hr).deriv

/-- The genuine nineteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_nineteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))))))))))))))))))
      (middleCubicNormalizedGapNineteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_eighteenth_middleCubicNormalizedGapOfRatio hx

/-- The iterated nineteenth derivative equals the explicit closed form. -/
theorem deriv_nineteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))))))))))))))))))) r = middleCubicNormalizedGapNineteenthDeriv r :=
  (hasDerivAt_nineteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma nineteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := nineteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma nineteenth_gapNumerator_neg_of_le_4 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 4) :
    nineteenthGapNumPoly r < 0 := by
  have hrep :
      (18889465931478580854784 : ℝ) * (-nineteenthGapNumPoly r) =
        34059684283 * (4 - r) ^ 37
        + 3763663254483 * r * (4 - r) ^ 36
        + 210094975519038 * r ^ 2 * (4 - r) ^ 35
        + 7885884731164470 * r ^ 3 * (4 - r) ^ 34
        + 223846751786541615 * r ^ 4 * (4 - r) ^ 33
        + 5123540928934665567 * r ^ 5 * (4 - r) ^ 32
        + 98267877604092417552 * r ^ 6 * (4 - r) ^ 31
        + 1615117570381504208592 * r ^ 7 * (4 - r) ^ 30
        + 23001767688070493741340 * r ^ 8 * (4 - r) ^ 29
        + 284780645304107770101180 * r ^ 9 * (4 - r) ^ 28
        + 3060552191014375762353672 * r ^ 10 * (4 - r) ^ 27
        + 28439075555083535764798632 * r ^ 11 * (4 - r) ^ 26
        + 227442295282221732143969532 * r ^ 12 * (4 - r) ^ 25
        + 1560972078377184138369222780 * r ^ 13 * (4 - r) ^ 24
        + 9230729320804944435117127920 * r ^ 14 * (4 - r) ^ 23
        + 48214739211404612800715794224 * r ^ 15 * (4 - r) ^ 22
        + 239019614705004220074963742074 * r ^ 16 * (4 - r) ^ 21
        + 1268646267001338064660759472394 * r ^ 17 * (4 - r) ^ 20
        + 7650824583418375348433453387700 * r ^ 18 * (4 - r) ^ 19
        + 48033922565067530008299548016900 * r ^ 19 * (4 - r) ^ 18
        + 278821359366654188054707516438050 * r ^ 20 * (4 - r) ^ 17
        + 1402985535092033648577598770581250 * r ^ 21 * (4 - r) ^ 16
        + 5970539850488025079214573713810800 * r ^ 22 * (4 - r) ^ 15
        + 21274088186687450111900333218868400 * r ^ 23 * (4 - r) ^ 14
        + 62963901079390490682422474109852300 * r ^ 24 * (4 - r) ^ 13
        + 152957358095701561873422830076162348 * r ^ 25 * (4 - r) ^ 12
        + 298813643443860053455074157043893128 * r ^ 26 * (4 - r) ^ 11
        + 452655107050952649825027809981443368 * r ^ 27 * (4 - r) ^ 10
        + 496478474715897418095629948508641100 * r ^ 28 * (4 - r) ^ 9
        + 345092555391448379632121127406291020 * r ^ 29 * (4 - r) ^ 8
        + 157791308952495652894319580902790288 * r ^ 30 * (4 - r) ^ 7
        + 377107408865326670817363152775060048 * r ^ 31 * (4 - r) ^ 6
        + 1281077790044862970015709031402911523 * r ^ 32 * (4 - r) ^ 5
        + 2396503825689380062858402631109915195 * r ^ 33 * (4 - r) ^ 4
        + 2742389318583209865268070388431207550 * r ^ 34 * (4 - r) ^ 3
        + 1965380129598730820850546968791007478 * r ^ 35 * (4 - r) ^ 2
        + 817760160822950354715350796585202023 * r ^ 36 * (4 - r)
        + 150784528817727984867813155152626903 * r ^ 37 := by
    unfold nineteenthGapNumPoly
    ring
  have hL : (0 : ℝ) < 18889465931478580854784 := by norm_num
  have h4 : 0 ≤ (4 : ℝ) - r := by linarith
  have hLM : (0 : ℝ) < (18889465931478580854784 : ℝ) * (-nineteenthGapNumPoly r) := by
    rw [hrep]
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  have hpos : 0 < -nineteenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
  linarith

private lemma nineteenth_gapNumerator_neg_of_le_18 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 18) :
    nineteenthGapNumPoly r < 0 := by
  by_cases h4 : r ≤ 4
  · exact nineteenth_gapNumerator_neg_of_le_4 hr h4
  · have h4le : 4 ≤ r := le_of_lt (lt_of_not_ge h4)
    let s : ℝ := r - 4
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have h14s : 0 ≤ 14 - s := by
      dsimp [s]
      linarith
    have hrep :
        (2551157786410604821449163217266219579080704 : ℝ) * (-nineteenthGapNumPoly r) =
        150784528817727984867813155152626903 * (14 - s) ^ 37
        + 22243463485271383238987162544864172269 * s * (14 - s) ^ 36
        + 1593961443301260069351577415669783021874 * s ^ 2 * (14 - s) ^ 35
        + 73922028229329678694308859424692053383430 * s ^ 3 * (14 - s) ^ 34
        + 2493873525920292567824062527310602064041135 * s ^ 4 * (14 - s) ^ 33
        + 65225382501089146963721103936004442283493749 * s ^ 5 * (14 - s) ^ 32
        + 1376298424190271949714000650322541355075642672 * s ^ 6 * (14 - s) ^ 31
        + 24074236565953461356612994290849335047050226192 * s ^ 7 * (14 - s) ^ 30
        + 355972480828264175833417257323237364962486245740 * s ^ 8 * (14 - s) ^ 29
        + 4514765635237415084073586564886069888504572309860 * s ^ 9 * (14 - s) ^ 28
        + 49665855522802447272240961994930042429518401446904 * s ^ 10 * (14 - s) ^ 27
        + 478037142201807074829739619818053373495437059505192 * s ^ 11 * (14 - s) ^ 26
        + 4053368775690470496284142338175925420426886523355932 * s ^ 12 * (14 - s) ^ 25
        + 30441148638935820973727331919576892991981874195072500 * s ^ 13 * (14 - s) ^ 24
        + 203342407095030856059799054885211080231571343696747600 * s ^ 14 * (14 - s) ^ 23
        + 1212063901590823610944774901089640637905803862005872240 * s ^ 15 * (14 - s) ^ 22
        + 6462477513367682492667738476599113273566469650756457570 * s ^ 16 * (14 - s) ^ 21
        + 30872490913048207086391166103387974529800361077036531670 * s ^ 17 * (14 - s) ^ 20
        + 132272980318766397984533060321942037680346463401168221100 * s ^ 18 * (14 - s) ^ 19
        + 508446197000047842226092337419549498838013555305424110500 * s ^ 19 * (14 - s) ^ 18
        + 1752934195373419032941460519962654398598332569458725222914 * s ^ 20 * (14 - s) ^ 17
        + 5415334930910222879068237772043546522914533223353598489142 * s ^ 21 * (14 - s) ^ 16
        + 14966543297096980996027252890990624649316528696896905252432 * s ^ 22 * (14 - s) ^ 15
        + 36917306000229314647687602839071386834387534392672964297840 * s ^ 23 * (14 - s) ^ 14
        + 81014803769357158117843283238919223001697802401295499044700 * s ^ 24 * (14 - s) ^ 13
        + 157513154469543156425296762523244753888862133145807332299188 * s ^ 25 * (14 - s) ^ 12
        + 269881854877589669691770403460936688979522750268993961687544 * s ^ 26 * (14 - s) ^ 11
        + 404757356348269213625765049265946066654293956911875610207784 * s ^ 27 * (14 - s) ^ 10
        + 526790541384321364422971981322546898204168746738751424859180 * s ^ 28 * (14 - s) ^ 9
        + 588434721415669465676595186535621857439834209222507136093860 * s ^ 29 * (14 - s) ^ 8
        + 556037641348084429859279808118108195141159864844159230517040 * s ^ 30 * (14 - s) ^ 7
        + 435976571329558903038651694361852028184516291833206017224720 * s ^ 31 * (14 - s) ^ 6
        + 276139624708896584920749793539730431044409902352622644399615 * s ^ 32 * (14 - s) ^ 5
        + 135849606565263607502877455602258219118440759110726836845605 * s ^ 33 * (14 - s) ^ 4
        + 48777264868524085334302906345927968033335356432316461626930 * s ^ 34 * (14 - s) ^ 3
        + 11417564064967648699025538519682313527109402635675529997318 * s ^ 35 * (14 - s) ^ 2
        + 1333387641616447186188441550676280283005294591917545912839 * s ^ 36 * (14 - s)
        + 11318365983407207548739339032236212114640388308237572029 * s ^ 37 := by
      dsimp [s]
      unfold nineteenthGapNumPoly
      ring
    have hL : (0 : ℝ) < 2551157786410604821449163217266219579080704 := by norm_num
    have hLM : (0 : ℝ) < (2551157786410604821449163217266219579080704 : ℝ) * (-nineteenthGapNumPoly r) := by
      rw [hrep]
      rcases eq_or_lt_of_le hs with h0 | hspos
      · rw [← h0]
        norm_num
      · positivity
    have hpos : 0 < -nineteenthGapNumPoly r := pos_of_mul_pos_right hLM hL.le
    linarith

private lemma nineteenth_gapNumerator_at_eighteen_neg :
    nineteenthGapNumPoly 18 < 0 := by
  unfold nineteenthGapNumPoly
  norm_num

private lemma nineteenth_gapNumerator_at_nineteen_pos :
    0 < nineteenthGapNumPoly 19 := by
  unfold nineteenthGapNumPoly
  norm_num

private lemma nineteenth_gapNumerator_at_453_25_neg :
    nineteenthGapNumPoly (453 / 25) < 0 := by
  unfold nineteenthGapNumPoly
  norm_num

private lemma nineteenth_gapNumerator_at_1813_100_pos :
    0 < nineteenthGapNumPoly (1813 / 100) := by
  unfold nineteenthGapNumPoly
  norm_num

private lemma nineteenth_gapNumPolyDeriv_pos_of_ge_18 {r : ℝ} (hr : 18 ≤ r) :
    0 < nineteenthGapNumPolyDeriv r := by
  let s : ℝ := r - 18
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep : nineteenthGapNumPolyDeriv r =
        635655159808 * s ^ 36
        + 414069207072768 * s ^ 35
        + 131016935834910720 * s ^ 34
        + 26825569894850887680 * s ^ 33
        + 3994773641950616616960 * s ^ 32
        + 461065715101689307987968 * s ^ 31
        + 42917961353067100454780928 * s ^ 30
        + 3310353637948797271733698560 * s ^ 29
        + 215729231097177050553259130880 * s ^ 28
        + 12051205517170453295631077212160 * s ^ 27
        + 583499733021259135379896626708480 * s ^ 26
        + 24698170777133730250396162011955200 * s ^ 25
        + 920058814302193721326341389187072000 * s ^ 24
        + 30322823857276954488284066117758156800 * s ^ 23
        + 887745121681932779961944048160801085440 * s ^ 22
        + 23158027768627351357820570222388958259712 * s ^ 21
        + 539468703024061391231701011480487014960312 * s ^ 20
        + 11238413148114082240243258780192609118442960 * s ^ 19
        + 209522486950606837232498301129433164458705745 * s ^ 18
        + 3495894184626996316873534937644575543291559170 * s ^ 17
        + 52168230597490756063970945499259995660455185797 * s ^ 16
        + 695320897361059373795189067998005996548024303792 * s ^ 15
        + 8259957205527482781179777011930602479241407099220 * s ^ 14
        + 87196742010749293005656538232994805827689355512440 * s ^ 13
        + 814797761377800763196527753782870562070590168659300 * s ^ 12
        + 6705424067300796358554638427403005244215404242392048 * s ^ 11
        + 48285881130691062446493600128247740983300458581950638 * s ^ 10
        + 301753031150541017362650577901741036742742074640889420 * s ^ 9
        + 1619317210777076569909968806376921026544036764348361750 * s ^ 8
        + 7360386335503765395552297935362419501540991238494946640 * s ^ 7
        + 27825898139090044777417159945838036498777908362544043172 * s ^ 6
        + 85340011917071360440241173966803452012506647658022696952 * s ^ 5
        + 204888110668466995042103852597333692343568120372454903740 * s ^ 4
        + 364639010836745960513557784922211238747526627637944594240 * s ^ 3
        + 438687718427781456465112140090336958542732550951225476105 * s ^ 2
        + 296391421308931120166305688869331218293170449592549998914 * s
        + 65329150016455750491791857605967173911685730322339696269 := by
    unfold nineteenthGapNumPolyDeriv
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma nineteenth_gapNumPoly_strictMonoOn_Ici_18 :
    StrictMonoOn nineteenthGapNumPoly (Ici (18 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := nineteenthGapNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (nineteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (nineteenthGapNumPoly_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 18 < x at hx
    exact nineteenth_gapNumPolyDeriv_pos_of_ge_18 hx.le

private lemma nineteenth_gapNumerator_neg_of_le_453_25 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 453 / 25) :
    nineteenthGapNumPoly r < 0 := by
  by_cases h18 : r ≤ 18
  · exact nineteenth_gapNumerator_neg_of_le_18 hr h18
  · have h18lt : (18 : ℝ) < r := lt_of_not_ge h18
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hmono := nineteenth_gapNumPoly_strictMonoOn_Ici_18
        h18lt.le (by norm_num : (18 : ℝ) ≤ 453 / 25) hlt
      exact lt_trans hmono nineteenth_gapNumerator_at_453_25_neg
    · rw [heq]
      exact nineteenth_gapNumerator_at_453_25_neg

private lemma nineteenth_gapNumerator_pos_of_ge_19 {r : ℝ} (hr : 19 ≤ r) :
    0 < nineteenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := nineteenth_gapNumPoly_strictMonoOn_Ici_18
      (by norm_num : (18 : ℝ) ≤ 19)
      (le_trans (by norm_num : (18 : ℝ) ≤ 19) hr) hlt
    exact lt_trans nineteenth_gapNumerator_at_nineteen_pos hmono
  · rw [← heq]
    exact nineteenth_gapNumerator_at_nineteen_pos

private lemma nineteenth_gapNumerator_pos_of_ge_1813_100 {r : ℝ}
    (hr : 1813 / 100 ≤ r) :
    0 < nineteenthGapNumPoly r := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · have hmono := nineteenth_gapNumPoly_strictMonoOn_Ici_18
      (by norm_num : (18 : ℝ) ≤ 1813 / 100)
      (le_trans (by norm_num : (18 : ℝ) ≤ 1813 / 100) hr) hlt
    exact lt_trans nineteenth_gapNumerator_at_1813_100_pos hmono
  · rw [← heq]
    exact nineteenth_gapNumerator_at_1813_100_pos

/-- The nineteenth derivative is strictly negative throughout `[0, 18]`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_neg_of_le_18 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 18) :
    middleCubicNormalizedGapNineteenthDeriv r < 0 := by
  have hnum : nineteenthGapNumPoly r < 0 :=
    nineteenth_gapNumerator_neg_of_le_18 hr hrle
  unfold middleCubicNormalizedGapNineteenthDeriv
  change 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (nineteenthGapDenominator_pos hr)

/-- Refined: the nineteenth derivative is strictly negative throughout `[0, 453/25]`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_neg_of_le_453_25 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 453 / 25) :
    middleCubicNormalizedGapNineteenthDeriv r < 0 := by
  have hnum : nineteenthGapNumPoly r < 0 :=
    nineteenth_gapNumerator_neg_of_le_453_25 hr hrle
  unfold middleCubicNormalizedGapNineteenthDeriv
  change 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (nineteenthGapDenominator_pos hr)

/-- The nineteenth derivative is strictly positive throughout `[1813/100, infinity)`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_1813_100 {r : ℝ}
    (hr : 1813 / 100 ≤ r) :
    0 < middleCubicNormalizedGapNineteenthDeriv r := by
  have hnum : 0 < nineteenthGapNumPoly r :=
    nineteenth_gapNumerator_pos_of_ge_1813_100 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapNineteenthDeriv
  change 0 < 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (nineteenthGapDenominator_pos hr0)

/-- The nineteenth derivative is strictly positive throughout `[19, infinity)`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_19 {r : ℝ}
    (hr : 19 ≤ r) :
    0 < middleCubicNormalizedGapNineteenthDeriv r := by
  have hnum : 0 < nineteenthGapNumPoly r :=
    nineteenth_gapNumerator_pos_of_ge_19 hr
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  unfold middleCubicNormalizedGapNineteenthDeriv
  change 0 < 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (nineteenthGapDenominator_pos hr0)

private lemma nineteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapNineteenthDeriv r = 0 ↔ nineteenthGapNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapNineteenthDeriv at h
    change 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hc | hN
      · norm_num at hc
      · exact hN
    · exact absurd hden (nineteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapNineteenthDeriv
    change 618718975875 * nineteenthGapNumPoly r /
      (262144 * (1 + r) ^ 20 * (r ^ 2 + r + 1) ^ 18 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

private lemma existsUnique_nineteenth_zero_between {a b : ℝ}
    (ha : 18 ≤ a) (hab : a < b)
    (hfa : nineteenthGapNumPoly a < 0) (hfb : 0 < nineteenthGapNumPoly b) :
    ∃! r : ℝ, r ∈ Ioo a b ∧ middleCubicNormalizedGapNineteenthDeriv r = 0 := by
  have hcont : ContinuousOn nineteenthGapNumPoly (Icc a b) := by
    intro x hx
    exact (nineteenthGapNumPoly_hasDerivAt x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (nineteenthGapNumPoly a) (nineteenthGapNumPoly b) :=
    ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo hab.le hcont hmem
  have hxN : nineteenthGapNumPoly x = 0 := hxval
  have hxzero : middleCubicNormalizedGapNineteenthDeriv x = 0 :=
    (nineteenthDeriv_eq_zero_iff (by linarith [ha, hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : nineteenthGapNumPoly y = 0 :=
    (nineteenthDeriv_eq_zero_iff (by linarith [ha, hy.1.1])).mp hy.2
  have hmono := nineteenth_gapNumPoly_strictMonoOn_Ici_18
  have hxI : x ∈ Ici (18 : ℝ) := by
    rw [mem_Ici]
    linarith [ha, hxmem.1]
  have hyI : y ∈ Ici (18 : ℝ) := by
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

/-- The nineteenth derivative has exactly one zero in `(18, 19)`. -/
theorem existsUnique_middleCubicNormalizedGapNineteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (18 : ℝ) 19 ∧
      middleCubicNormalizedGapNineteenthDeriv r = 0 :=
  existsUnique_nineteenth_zero_between (by norm_num) (by norm_num)
    nineteenth_gapNumerator_at_eighteen_neg nineteenth_gapNumerator_at_nineteen_pos

/-- The nineteenth derivative has exactly one zero in the tighter fresh
rational bracket `(453/25, 1813/100)`. -/
theorem existsUnique_middleCubicNormalizedGapNineteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((453 / 25 : ℝ)) ((1813 / 100 : ℝ)) ∧
      middleCubicNormalizedGapNineteenthDeriv r = 0 :=
  existsUnique_nineteenth_zero_between (by norm_num) (by norm_num)
    nineteenth_gapNumerator_at_453_25_neg nineteenth_gapNumerator_at_1813_100_pos

/-- The eighteenth derivative is strictly decreasing on `[0, 18]`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_strictAntiOn_Icc_zero_18 :
    StrictAntiOn middleCubicNormalizedGapEighteenthDeriv (Icc (0 : ℝ) 18) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapNineteenthDeriv_neg_of_le_18 hx.1.le hx.2.le

/-- Refined: the eighteenth derivative is strictly decreasing on `[0, 453/25]`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_strictAntiOn_Icc_zero_453_25 :
    StrictAntiOn middleCubicNormalizedGapEighteenthDeriv (Icc (0 : ℝ) (453 / 25)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapNineteenthDeriv_neg_of_le_453_25 hx.1.le hx.2.le

/-- The eighteenth derivative is strictly increasing on `[1813/100, infinity)`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_strictMonoOn_Ici_1813_100 :
    StrictMonoOn middleCubicNormalizedGapEighteenthDeriv (Ici ((1813 / 100 : ℝ))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (1813 / 100 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1813 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1813 / 100 : ℝ) < x at hx
    exact middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_1813_100 hx.le

/-- The eighteenth derivative is strictly increasing on `[19, infinity)`. -/
theorem middleCubicNormalizedGapEighteenthDeriv_strictMonoOn_Ici_19 :
    StrictMonoOn middleCubicNormalizedGapEighteenthDeriv (Ici (19 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (19 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (19 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (19 : ℝ) < x at hx
    exact middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_19 hx.le

/-- The seventeenth derivative is concave on `[0, 18]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_concaveOn_Icc_zero_18 :
    ConcaveOn ℝ (Icc (0 : ℝ) 18) middleCubicNormalizedGapSeventeenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighteenthDeriv)
    (f'' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapNineteenthDeriv_neg_of_le_18 hx.1.le hx.2.le).le

/-- Refined: the seventeenth derivative is concave on `[0, 453/25]`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_concaveOn_Icc_zero_453_25 :
    ConcaveOn ℝ (Icc (0 : ℝ) (453 / 25)) middleCubicNormalizedGapSeventeenthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapEighteenthDeriv)
    (f'' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapNineteenthDeriv_neg_of_le_453_25 hx.1.le hx.2.le).le

/-- The seventeenth derivative is convex on `[1813/100, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_convexOn_Ici_1813_100 :
    ConvexOn ℝ (Ici ((1813 / 100 : ℝ))) middleCubicNormalizedGapSeventeenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighteenthDeriv)
    (f'' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (1813 / 100 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1813 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1813 / 100 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (1813 / 100 : ℝ) < x at hx
    exact (middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_1813_100 hx.le).le

/-- The seventeenth derivative is convex on `[19, infinity)`. -/
theorem middleCubicNormalizedGapSeventeenthDeriv_convexOn_Ici_19 :
    ConvexOn ℝ (Ici (19 : ℝ)) middleCubicNormalizedGapSeventeenthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapEighteenthDeriv)
    (f'' := middleCubicNormalizedGapNineteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (19 : ℝ) ≤ x at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (19 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapSeventeenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (19 : ℝ) < x at hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_of_le_of_lt (by norm_num) hx)
    exact (hasDerivAt_middleCubicNormalizedGapEighteenthDeriv hx0).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (19 : ℝ) < x at hx
    exact (middleCubicNormalizedGapNineteenthDeriv_pos_of_ge_19 hx.le).le

/-- Exact nineteenth derivative at `0`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_zero :
    middleCubicNormalizedGapNineteenthDeriv 0 = -21073372978203593672625 / 262144 := by
  unfold middleCubicNormalizedGapNineteenthDeriv
  norm_num

private lemma nineteenth_gapSqrt_onehundredsixty_eightysevenths :
    Real.sqrt ((160 / 87 : ℝ) ^ 2 + 160 / 87 + 1) = 217 / 87 := by
  rw [show (160 / 87 : ℝ) ^ 2 + 160 / 87 + 1 = (217 / 87) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact nineteenth derivative at the fresh Eisenstein root ratio `160 / 87`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_onehundredsixty_eightysevenths :
    middleCubicNormalizedGapNineteenthDeriv (160 / 87) =
      -726744437904295121972398985510815380298612846253030301779702171977269634933064825534524587803651750106722604581932666721870921235565027379625 / 20051015485832443965225402992981728389478044250819487237092848857382119125301254315037119027519914487042987891913090170502926598668288 := by
  unfold middleCubicNormalizedGapNineteenthDeriv
  rw [nineteenth_gapSqrt_onehundredsixty_eightysevenths]
  norm_num

private lemma nineteenth_gapSqrt_eightyseven_onehundredsixtieths :
    Real.sqrt ((87 / 160 : ℝ) ^ 2 + 87 / 160 + 1) = 217 / 160 := by
  rw [show (87 / 160 : ℝ) ^ 2 + 87 / 160 + 1 = (217 / 160) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact nineteenth derivative at the fresh Eisenstein root ratio `87 / 160`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_eightyseven_onehundredsixtieths :
    middleCubicNormalizedGapNineteenthDeriv (87 / 160) =
      -850539376754720920106302176456032497001172599202597287010798937573520930021004320456732549575112679016242156154336051200000000000000000000000 / 76488553946809554921056377384116090352928330424573849628802676610496975423054711589954830274657876918956710403110848123561579127 := by
  unfold middleCubicNormalizedGapNineteenthDeriv
  rw [nineteenth_gapSqrt_eightyseven_onehundredsixtieths]
  norm_num

private lemma nineteenth_gapSqrt_onehundredsixtyeight_eightyfifths :
    Real.sqrt ((168 / 85 : ℝ) ^ 2 + 168 / 85 + 1) = 223 / 85 := by
  rw [show (168 / 85 : ℝ) ^ 2 + 168 / 85 + 1 = (223 / 85) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact nineteenth derivative at the fresh Eisenstein root ratio `168 / 85`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_onehundredsixtyeight_eightyfifths :
    middleCubicNormalizedGapNineteenthDeriv (168 / 85) =
      -325682164981076509561954601720363054162830996769359265750971834442267066750926957166569156867370202775516311298196271006823986955296993255615234375 / 21224506110178546856661346354334149179465155438898941315063459421347235688727524754794343603255560095071081270247752851872003098036292288512 := by
  unfold middleCubicNormalizedGapNineteenthDeriv
  rw [nineteenth_gapSqrt_onehundredsixtyeight_eightyfifths]
  norm_num

private lemma nineteenth_gapSqrt_eightyfive_onehundredsixtyeighths :
    Real.sqrt ((85 / 168 : ℝ) ^ 2 + 85 / 168 + 1) = 223 / 168 := by
  rw [show (85 / 168 : ℝ) ^ 2 + 85 / 168 + 1 = (223 / 168) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact nineteenth derivative at the fresh Eisenstein root ratio `85 / 168`. -/
theorem middleCubicNormalizedGapNineteenthDeriv_eightyfive_onehundredsixtyeighths :
    middleCubicNormalizedGapNineteenthDeriv (85 / 168) =
      -1518096379119308455075539579534238865706890247863056839638860607296215223290321079487573779889373490638378418762804532901788071393950191000223744000 / 80965065422739207674641976754509541242466565852733388195279920277966444735441302317788481152555694942745518761626254470336925880570573 := by
  unfold middleCubicNormalizedGapNineteenthDeriv
  rw [nineteenth_gapSqrt_eightyfive_onehundredsixtyeighths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioNineteenthDerivatives

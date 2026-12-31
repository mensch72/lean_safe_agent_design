import Trial.Power.OwnReference.MiddleCubicGapRatioTwelfthDerivatives

/-!
# Thirteenth-order derivative statics of the normalized middle-cubic critical gap

For `g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit thirteenth derivative

`g^(13)(r) = 2027025 * M(r) / (4096 * (1+r)^14 * (r^2+r+1)^12 * sqrt (r^2+r+1))`,

where `M` is the primitive degree-twenty-five polynomial below. A Bernstein
certificate shows that `M < 0` on `[0, 12]`, and a shifted expansion shows that
`M > 0` on `[13, infinity)`; the derivative numerator is strictly increasing on
`[12, infinity)`, with exact pointwise signs at `62/5` and `25/2` producing the
unique zero brackets `(12, 13)` and `(62/5, 25/2)`. Shape refinement gives strict
decrease/increase of the twelfth derivative and concavity/convexity of the eleventh
derivative at the fresh rational thresholds `62/5` and `25/2`. Exact values are
recorded at zero and at the fresh Eisenstein root ratios `19/80`, `80/19`, `40/77`,
`77/40`, and `261/19`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives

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

/-- The explicit thirteenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapThirteenthDeriv (r : ℝ) : ℝ :=
  2027025 * (4194304 * r ^ 25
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
    - 8259235) /
    (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
      Real.sqrt (r ^ 2 + r + 1))

private def thirteenthNumPoly (r : ℝ) : ℝ :=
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

private def thirteenthNumPolyDeriv (r : ℝ) : ℝ :=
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

private lemma thirteenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_thirteenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_thirteenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_thirteenth_gapRadicand r).sqrt (thirteenth_gapRadicand_pos r).ne'

private noncomputable def thirteenthTwelfthNumPolynomial : Polynomial ℝ :=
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

private lemma thirteenth_twelfthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 155925 * (-2097152 * x ^ 23
      - 3670016 * x ^ 22
      + 135528448 * x ^ 21
      + 1325367296 * x ^ 20
      + 6587187200 * x ^ 19
      + 21617057792 * x ^ 18
      + 50987126784 * x ^ 17
      + 89682472704 * x ^ 16
      + 119538002496 * x ^ 15
      + 121955056432 * x ^ 14
      + 98711673016 * x ^ 13
      + 74185037719 * x ^ 12
      + 70369249340 * x ^ 11
      + 83685466454 * x ^ 10
      + 92264113460 * x ^ 9
      + 81712427937 * x ^ 8
      + 56816663352 * x ^ 7
      + 31249854276 * x ^ 6
      + 13747181248 * x ^ 5
      + 4872658249 * x ^ 4
      + 1385192140 * x ^ 3
      + 306048662 * x ^ 2
      + 47909588 * x
      + 4146719))
      (155925 * (-48234496 * r ^ 22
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
      + 47909588)) r := by
  have h := (thirteenthTwelfthNumPolynomial.hasDerivAt r).const_mul 155925
  have hfun : (fun x : ℝ => 155925 * thirteenthTwelfthNumPolynomial.eval x) =
      (fun x : ℝ => 155925 * (-2097152 * x ^ 23
      - 3670016 * x ^ 22
      + 135528448 * x ^ 21
      + 1325367296 * x ^ 20
      + 6587187200 * x ^ 19
      + 21617057792 * x ^ 18
      + 50987126784 * x ^ 17
      + 89682472704 * x ^ 16
      + 119538002496 * x ^ 15
      + 121955056432 * x ^ 14
      + 98711673016 * x ^ 13
      + 74185037719 * x ^ 12
      + 70369249340 * x ^ 11
      + 83685466454 * x ^ 10
      + 92264113460 * x ^ 9
      + 81712427937 * x ^ 8
      + 56816663352 * x ^ 7
      + 31249854276 * x ^ 6
      + 13747181248 * x ^ 5
      + 4872658249 * x ^ 4
      + 1385192140 * x ^ 3
      + 306048662 * x ^ 2
      + 47909588 * x
      + 4146719)) := by
    funext x
    simp [thirteenthTwelfthNumPolynomial] ; ring
  rw [hfun] at h
  convert h using 1
  simp [thirteenthTwelfthNumPolynomial]
  ring

private lemma thirteenth_twelfthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 2048 * (1 + x) ^ 13 * (x ^ 2 + x + 1) ^ 11 *
        Real.sqrt (x ^ 2 + x + 1))
      (2048 * ((13 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 11 +
          (1 + r) ^ 13 * (11 * (r ^ 2 + r + 1) ^ 10 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        2048 * ((1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow13 : HasDerivAt (fun x : ℝ => (1 + x) ^ 13)
      (13 * (1 + r) ^ 12) r := by
    convert hone.pow 13 using 1
    norm_num
  have hQ := hasDerivAt_thirteenth_gapRadicand r
  have hQ11 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 11)
      (11 * (r ^ 2 + r + 1) ^ 10 * (2 * r + 1)) r := by
    convert hQ.pow 11 using 1
  have hsqrt := hasDerivAt_thirteenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 13 * (x ^ 2 + x + 1) ^ 11)
      (13 * (1 + r) ^ 12 * (r ^ 2 + r + 1) ^ 11 +
        (1 + r) ^ 13 * (11 * (r ^ 2 + r + 1) ^ 10 * (2 * r + 1))) r :=
    hpow13.mul hQ11
  have h := (hprod.const_mul 2048).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit twelfth-derivative function has the stated thirteenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapTwelfthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapTwelfthDeriv
      (middleCubicNormalizedGapThirteenthDeriv r) r := by
  have hN := thirteenth_twelfthNumerator_hasDerivAt r
  have hD := thirteenth_twelfthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (thirteenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      2048 * (1 + r) ^ 13 * (r ^ 2 + r + 1) ^ 11 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapTwelfthDeriv middleCubicNormalizedGapThirteenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (thirteenth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit twelfth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapTwelfthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapTwelfthDeriv r =
      middleCubicNormalizedGapThirteenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hr).deriv

/-- The genuine thirteenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_thirteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))))))
      (middleCubicNormalizedGapThirteenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_twelfth_middleCubicNormalizedGapOfRatio hx

/-- The iterated thirteenth derivative equals the explicit closed form. -/
theorem deriv_thirteenth_middleCubicNormalizedGapOfRatio {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))))) r = middleCubicNormalizedGapThirteenthDeriv r :=
  (hasDerivAt_thirteenth_middleCubicNormalizedGapOfRatio hr).deriv

private lemma thirteenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := thirteenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma thirteenth_gapNumerator_neg_of_le_12 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 12) :
    thirteenthNumPoly r < 0 := by
  have hrep :
      -thirteenthNumPoly r =
        (1 / 953962166440690129601298432 : ℝ) *
          (8259235 * (12 - r) ^ 25
          + 1430180983 * r * (12 - r) ^ 24
          + 130377781956 * r ^ 2 * (12 - r) ^ 23
          + 8239054692932 * r ^ 3 * (12 - r) ^ 22
          + 404853595851134 * r ^ 4 * (12 - r) ^ 21
          + 16385931853635414 * r ^ 5 * (12 - r) ^ 20
          + 559483302014942116 * r ^ 6 * (12 - r) ^ 19
          + 16149091784058436612 * r ^ 7 * (12 - r) ^ 18
          + 390413897373980715669 * r ^ 8 * (12 - r) ^ 17
          + 7799564115147608005073 * r ^ 9 * (12 - r) ^ 16
          + 126874507835021092133960 * r ^ 10 * (12 - r) ^ 15
          + 1655323312497263666074824 * r ^ 11 * (12 - r) ^ 14
          + 17152291176291106535351428 * r ^ 12 * (12 - r) ^ 13
          + 145133147035053339258601876 * r ^ 13 * (12 - r) ^ 12
          + 1195186395847612650278218152 * r ^ 14 * (12 - r) ^ 11
          + 13201103422164571004892680936 * r ^ 15 * (12 - r) ^ 10
          + 180731060636378447133411745661 * r ^ 16 * (12 - r) ^ 9
          + 2208876822160152255854418601737 * r ^ 17 * (12 - r) ^ 8
          + 21079941103218612995431843989364 * r ^ 18 * (12 - r) ^ 7
          + 152723404574952311652363103665268 * r ^ 19 * (12 - r) ^ 6
          + 830069940234882528623134148649438 * r ^ 20 * (12 - r) ^ 5
          + 3309725069092701020080792473169526 * r ^ 21 * (12 - r) ^ 4
          + 9239354118211831523740843346283572 * r ^ 22 * (12 - r) ^ 3
          + 16361161883466653892177916200371604 * r ^ 23 * (12 - r) ^ 2
          + 14210889777819491549799393101002603 * r ^ 24 * (12 - r)
          + 474535808488985107893491298276175 * r ^ 25) := by
    unfold thirteenthNumPoly
    ring
  have hc : 0 ≤ (12 : ℝ) - r := by linarith
  have hpos : 0 < -thirteenthNumPoly r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  linarith

private lemma thirteenth_gapNumerator_pos_of_ge_13 {r : ℝ} (hr : 13 ≤ r) :
    0 < thirteenthNumPoly r := by
  let s : ℝ := r - 13
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      thirteenthNumPoly r =
        (3889979674362454315652352838582272
          + 13705679235713259913004743756738560 * s
          + 17862598934406906698578214646743040 * s ^ 2
          + 13314066845228736758465162211256320 * s ^ 3
          + 6693407880976250633776309551406080 * s ^ 4
          + 2470442556965503131215528942806272 * s ^ 5
          + 704153356410169304266849127940096 * s ^ 6
          + 160184309140204628871561634987776 * s ^ 7
          + 29745782738440167566767158639936 * s ^ 8
          + 4581221346763711651692562943376 * s ^ 9
          + 591806920829184499239896937984 * s ^ 10
          + 64629288688906705845014567976 * s ^ 11
          + 5997418896673416604514647476 * s ^ 12
          + 474275451223296946567142211 * s ^ 13
          + 31987344666442595171064216 * s ^ 14
          + 1837742984306225015981280 * s ^ 15
          + 89642199014396174382720 * s ^ 16
          + 3691379397340415468160 * s ^ 17
          + 127228692776444835840 * s ^ 18
          + 3625279888150609920 * s ^ 19
          + 83912179528826880 * s ^ 20
          + 1538115618766848 * s ^ 21
          + 21487122382848 * s ^ 22
          + 214950739968 * s ^ 23
          + 1371537408 * s ^ 24
          + 4194304 * s ^ 25) := by
    unfold thirteenthNumPoly
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma thirteenth_gapNumerator_at_sixtyTwo_fifths_neg :
    thirteenthNumPoly (62 / 5) < 0 := by
  unfold thirteenthNumPoly
  norm_num

private lemma thirteenth_gapNumerator_at_twentyfive_halves_pos :
    0 < thirteenthNumPoly (25 / 2) := by
  unfold thirteenthNumPoly
  norm_num

private noncomputable def thirteenthGapNumPolynomial : Polynomial ℝ :=
  Polynomial.C (4194304) * Polynomial.X ^ 25 +
    Polynomial.C (8388608) * Polynomial.X ^ 24 +
    Polynomial.C (-317718528) * Polynomial.X ^ 23 +
    Polynomial.C (-3395551232) * Polynomial.X ^ 22 +
    Polynomial.C (-18404835328) * Polynomial.X ^ 21 +
    Polynomial.C (-65891696640) * Polynomial.X ^ 20 +
    Polynomial.C (-169525723136) * Polynomial.X ^ 19 +
    Polynomial.C (-324341991424) * Polynomial.X ^ 18 +
    Polynomial.C (-465675636096) * Polynomial.X ^ 17 +
    Polynomial.C (-497773320704) * Polynomial.X ^ 16 +
    Polynomial.C (-393248231200) * Polynomial.X ^ 15 +
    Polynomial.C (-258896790792) * Polynomial.X ^ 14 +
    Polynomial.C (-253406356973) * Polynomial.X ^ 13 +
    Polynomial.C (-419089039327) * Polynomial.X ^ 12 +
    Polynomial.C (-627412932558) * Polynomial.X ^ 11 +
    Polynomial.C (-709578797786) * Polynomial.X ^ 10 +
    Polynomial.C (-612997967719) * Polynomial.X ^ 9 +
    Polynomial.C (-416158841061) * Polynomial.X ^ 8 +
    Polynomial.C (-227447382644) * Polynomial.X ^ 7 +
    Polynomial.C (-102207830116) * Polynomial.X ^ 6 +
    Polynomial.C (-38464052907) * Polynomial.X ^ 5 +
    Polynomial.C (-12239089721) * Polynomial.X ^ 4 +
    Polynomial.C (-3250057534) * Polynomial.X ^ 3 +
    Polynomial.C (-684244506) * Polynomial.X ^ 2 +
    Polynomial.C (-101975009) * Polynomial.X ^ 1 +
    Polynomial.C (-8259235) * Polynomial.X ^ 0

private lemma thirteenth_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt thirteenthNumPoly (thirteenthNumPolyDeriv r) r := by
  have h := thirteenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => thirteenthGapNumPolynomial.eval x) = thirteenthNumPoly := by
    funext x
    simp [thirteenthGapNumPolynomial, thirteenthNumPoly] ; ring
  rw [hfun] at h
  convert h using 1
  simp [thirteenthGapNumPolynomial, thirteenthNumPolyDeriv]
  ring

private lemma thirteenth_gapNumeratorDeriv_pos_of_ge_12 {r : ℝ} (hr : 12 ≤ r) :
    0 < thirteenthNumPolyDeriv r := by
  let s : ℝ := r - 12
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      thirteenthNumPolyDeriv r =
        (195624547132905321038509220341519
          + 2532492364409800151874446232511644 * s
          + 4277267100611098457627172362116758 * s ^ 2
          + 3630506373830149197477336357192652 * s ^ 3
          + 1986939505836606940140961173164745 * s ^ 4
          + 780951185353732763551523498062536 * s ^ 5
          + 233924873783730069649112589835636 * s ^ 6
          + 55407205203746607215231961849912 * s ^ 7
          + 10634898711542917427626664308113 * s ^ 8
          + 1682235153456635330001356921740 * s ^ 9
          + 221861329130163674121910345782 * s ^ 10
          + 24588110625950477380028553852 * s ^ 11
          + 2301046203175995048468806839 * s ^ 12
          + 182257195689645171397351056 * s ^ 13
          + 12217609479653614831476000 * s ^ 14
          + 691498399360304541220864 * s ^ 15
          + 32881177506499145898624 * s ^ 16
          + 1303130218484318957568 * s ^ 17
          + 42537128651830607872 * s ^ 18
          + 1124179003156070400 * s ^ 19
          + 23458229125545984 * s ^ 20
          + 372067361357824 * s ^ 21
          + 4215719067648 * s ^ 22
          + 30400315392 * s ^ 23
          + 104857600 * s ^ 24) := by
    unfold thirteenthNumPolyDeriv
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma thirteenth_gapNumerator_strictMonoOn_Ici_12 :
    StrictMonoOn thirteenthNumPoly (Ici (12 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := thirteenthNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (thirteenth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (thirteenth_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 12 < x at hx
    exact thirteenth_gapNumeratorDeriv_pos_of_ge_12 hx.le

private lemma thirteenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapThirteenthDeriv r = 0 ↔ thirteenthNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapThirteenthDeriv at h
    change 2027025 * thirteenthNumPoly r /
      (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h2027025 | hN
      · norm_num at h2027025
      · exact hN
    · exact absurd hden (thirteenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapThirteenthDeriv
    change 2027025 * thirteenthNumPoly r /
      (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The thirteenth derivative has exactly one zero in `(12, 13)`. -/
theorem existsUnique_middleCubicNormalizedGapThirteenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (12 : ℝ) 13 ∧
      middleCubicNormalizedGapThirteenthDeriv r = 0 := by
  have ha : (12 : ℝ) ≤ 13 := by norm_num
  have hcont : ContinuousOn thirteenthNumPoly (Icc (12 : ℝ) 13) := by
    intro x hx
    exact (thirteenth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  have hfa : thirteenthNumPoly (12 : ℝ) < 0 :=
    thirteenth_gapNumerator_neg_of_le_12 (r := (12 : ℝ)) (by norm_num) le_rfl
  have hfb : 0 < thirteenthNumPoly (13 : ℝ) :=
    thirteenth_gapNumerator_pos_of_ge_13 (r := (13 : ℝ)) le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (thirteenthNumPoly (12 : ℝ))
      (thirteenthNumPoly (13 : ℝ)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : thirteenthNumPoly x = 0 := by linarith [hxval]
  have hxzero : middleCubicNormalizedGapThirteenthDeriv x = 0 :=
    (thirteenthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : thirteenthNumPoly y = 0 :=
    (thirteenthDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := thirteenth_gapNumerator_strictMonoOn_Ici_12
  have hxI : x ∈ Ici (12 : ℝ) := hxmem.1.le
  have hyI : y ∈ Ici (12 : ℝ) := hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

/-- The thirteenth derivative has exactly one zero in the tighter fresh
rational bracket `(62/5, 25/2)`. -/
theorem existsUnique_middleCubicNormalizedGapThirteenthDeriv_eq_zero_bracket :
    ∃! r : ℝ, r ∈ Ioo ((62 / 5 : ℝ)) ((25 / 2 : ℝ)) ∧
      middleCubicNormalizedGapThirteenthDeriv r = 0 := by
  have ha : ((62 / 5 : ℝ)) ≤ (25 / 2 : ℝ) := by norm_num
  have hcont : ContinuousOn thirteenthNumPoly (Icc ((62 / 5 : ℝ)) ((25 / 2 : ℝ))) := by
    intro x hx
    exact (thirteenth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  have hfa : thirteenthNumPoly ((62 / 5 : ℝ)) < 0 :=
    thirteenth_gapNumerator_at_sixtyTwo_fifths_neg
  have hfb : 0 < thirteenthNumPoly ((25 / 2 : ℝ)) :=
    thirteenth_gapNumerator_at_twentyfive_halves_pos
  have hmem : (0 : ℝ) ∈ Ioo (thirteenthNumPoly ((62 / 5 : ℝ)))
      (thirteenthNumPoly ((25 / 2 : ℝ))) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : thirteenthNumPoly x = 0 := by linarith [hxval]
  have hxzero : middleCubicNormalizedGapThirteenthDeriv x = 0 :=
    (thirteenthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : thirteenthNumPoly y = 0 :=
    (thirteenthDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := thirteenth_gapNumerator_strictMonoOn_Ici_12
  have hxI : x ∈ Ici (12 : ℝ) := le_trans (by norm_num : (12 : ℝ) ≤ 62 / 5) hxmem.1.le
  have hyI : y ∈ Ici (12 : ℝ) := le_trans (by norm_num : (12 : ℝ) ≤ 62 / 5) hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

/-- The thirteenth derivative is strictly negative throughout `[0, 12]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_neg_of_le_12 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 12) :
    middleCubicNormalizedGapThirteenthDeriv r < 0 := by
  have hnum : thirteenthNumPoly r < 0 :=
    thirteenth_gapNumerator_neg_of_le_12 hr hrle
  unfold middleCubicNormalizedGapThirteenthDeriv
  change 2027025 * thirteenthNumPoly r /
      (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (thirteenthGapDenominator_pos hr)

/-- The thirteenth derivative is strictly positive throughout `[13, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_13 {r : ℝ}
    (hr : 13 ≤ r) :
    0 < middleCubicNormalizedGapThirteenthDeriv r := by
  have hnum : 0 < thirteenthNumPoly r :=
    thirteenth_gapNumerator_pos_of_ge_13 hr
  unfold middleCubicNormalizedGapThirteenthDeriv
  change 0 < 2027025 * thirteenthNumPoly r /
      (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (thirteenthGapDenominator_pos (by linarith))

private lemma thirteenth_gapNumerator_neg_between_12_and_62_5 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 62 / 5) :
    thirteenthNumPoly r < 0 := by
  by_cases hle : r ≤ 12
  · exact thirteenth_gapNumerator_neg_of_le_12 hr hle
  · have h12lt : (12 : ℝ) < r := lt_of_not_ge hle
    rcases lt_or_eq_of_le hrle with hlt | heq
    · have hmono := thirteenth_gapNumerator_strictMonoOn_Ici_12
        h12lt.le (by norm_num : (12 : ℝ) ≤ 62 / 5) hlt
      exact lt_trans hmono thirteenth_gapNumerator_at_sixtyTwo_fifths_neg
    · rw [heq]
      exact thirteenth_gapNumerator_at_sixtyTwo_fifths_neg

/-- The thirteenth derivative is strictly negative throughout `[0, 62/5]`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_neg_of_le_62_5 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 62 / 5) :
    middleCubicNormalizedGapThirteenthDeriv r < 0 := by
  have hnum : thirteenthNumPoly r < 0 :=
    thirteenth_gapNumerator_neg_between_12_and_62_5 hr hrle
  unfold middleCubicNormalizedGapThirteenthDeriv
  change 2027025 * thirteenthNumPoly r /
      (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (thirteenthGapDenominator_pos hr)

/-- The thirteenth derivative is strictly positive throughout `[25/2, infinity)`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_25_2 {r : ℝ}
    (hr : 25 / 2 ≤ r) :
    0 < middleCubicNormalizedGapThirteenthDeriv r := by
  have hnum : 0 < thirteenthNumPoly r := by
    by_cases h13 : 13 ≤ r
    · exact thirteenth_gapNumerator_pos_of_ge_13 h13
    · rcases lt_or_eq_of_le hr with h | h
      · exact lt_trans thirteenth_gapNumerator_at_twentyfive_halves_pos
          (thirteenth_gapNumerator_strictMonoOn_Ici_12
            (by norm_num : (12 : ℝ) ≤ 25 / 2) (by linarith : (12 : ℝ) ≤ r) h)
      · rw [← h]
        exact thirteenth_gapNumerator_at_twentyfive_halves_pos
  unfold middleCubicNormalizedGapThirteenthDeriv
  change 0 < 2027025 * thirteenthNumPoly r /
    (4096 * (1 + r) ^ 14 * (r ^ 2 + r + 1) ^ 12 *
      Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (thirteenthGapDenominator_pos (by linarith))

/-- The twelfth derivative is strictly decreasing on `[0, 12]`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_strictAntiOn_Icc_zero_12 :
    StrictAntiOn middleCubicNormalizedGapTwelfthDeriv (Icc (0 : ℝ) 12) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapThirteenthDeriv_neg_of_le_12 hx.1.le hx.2.le

/-- The twelfth derivative is strictly increasing on `[13, infinity)`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_strictMonoOn_Ici_13 :
    StrictMonoOn middleCubicNormalizedGapTwelfthDeriv (Ici (13 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change (13 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (13 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (13 : ℝ) < x at hx
    exact middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_13 (by linarith)

/-- Refined: the twelfth derivative is strictly decreasing on `[0, 62/5]`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_strictAntiOn_Icc_zero_62_5 :
    StrictAntiOn middleCubicNormalizedGapTwelfthDeriv (Icc (0 : ℝ) (62 / 5)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapThirteenthDeriv_neg_of_le_62_5 hx.1.le hx.2.le

/-- Refined: the twelfth derivative is strictly increasing on `[25/2, infinity)`. -/
theorem middleCubicNormalizedGapTwelfthDeriv_strictMonoOn_Ici_25_2 :
    StrictMonoOn middleCubicNormalizedGapTwelfthDeriv (Ici (25 / 2 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_
  · intro x hx
    change ((25 / 2 : ℝ)) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change ((25 / 2 : ℝ)) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change ((25 / 2 : ℝ)) < x at hx
    exact middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_25_2 (by linarith)

/-- The eleventh derivative is concave on `[0, 12]`. -/
theorem middleCubicNormalizedGapEleventhDeriv_concaveOn_Icc_zero_12 :
    ConcaveOn ℝ (Icc (0 : ℝ) 12) middleCubicNormalizedGapEleventhDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapTwelfthDeriv)
    (f'' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapThirteenthDeriv_neg_of_le_12 hx.1.le hx.2.le).le

/-- The eleventh derivative is convex on `[13, infinity)`. -/
theorem middleCubicNormalizedGapEleventhDeriv_convexOn_Ici_13 :
    ConvexOn ℝ (Ici (13 : ℝ)) middleCubicNormalizedGapEleventhDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapTwelfthDeriv)
    (f'' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change (13 : ℝ) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (13 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (13 : ℝ) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change (13 : ℝ) < x at hx
    exact (middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_13 hx.le).le

/-- Refined: the eleventh derivative is concave on `[0, 62/5]`. -/
theorem middleCubicNormalizedGapEleventhDeriv_concaveOn_Icc_zero_62_5 :
    ConcaveOn ℝ (Icc (0 : ℝ) (62 / 5)) middleCubicNormalizedGapEleventhDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapTwelfthDeriv)
    (f'' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapThirteenthDeriv_neg_of_le_62_5 hx.1.le hx.2.le).le

/-- Refined: the eleventh derivative is convex on `[25/2, infinity)`. -/
theorem middleCubicNormalizedGapEleventhDeriv_convexOn_Ici_25_2 :
    ConvexOn ℝ (Ici (25 / 2 : ℝ)) middleCubicNormalizedGapEleventhDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapTwelfthDeriv)
    (f'' := middleCubicNormalizedGapThirteenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change ((25 / 2 : ℝ)) ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change ((25 / 2 : ℝ)) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEleventhDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change ((25 / 2 : ℝ)) < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapTwelfthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change ((25 / 2 : ℝ)) < x at hx
    exact (middleCubicNormalizedGapThirteenthDeriv_pos_of_ge_25_2 hx.le).le

/-- Exact thirteenth derivative at `0`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_zero :
    middleCubicNormalizedGapThirteenthDeriv 0 = -16741675825875 / 4096 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  norm_num

private lemma thirteenth_gapSqrt_nineteen_eightieths :
    Real.sqrt ((19 / 80 : ℝ) ^ 2 + 19 / 80 + 1) = 91 / 80 := by
  rw [show (19 / 80 : ℝ) ^ 2 + 19 / 80 + 1 = (91 / 80) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact thirteenth derivative at the fresh Eisenstein root ratio `19/80`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_nineteen_eightieths :
    middleCubicNormalizedGapThirteenthDeriv (19 / 80) =
      -31415924620228589501455523654838381455258507088120771339479941120000000000000000 / 144847297262985349450043847184701208916916080325862970071257755342049453 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  rw [thirteenth_gapSqrt_nineteen_eightieths]
  norm_num

private lemma thirteenth_gapSqrt_eighty_nineteenths :
    Real.sqrt ((80 / 19 : ℝ) ^ 2 + 80 / 19 + 1) = 91 / 19 := by
  rw [show (80 / 19 : ℝ) ^ 2 + 80 / 19 + 1 = (91 / 19) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact thirteenth derivative at the fresh Eisenstein root ratio `80/19`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_eighty_nineteenths :
    middleCubicNormalizedGapThirteenthDeriv (80 / 19) =
      -232864593796356872409586846995515546838802236369581766832748089881485261375 / 593294529589187991347379598068536151723688265014734725411871765881034559488 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  rw [thirteenth_gapSqrt_eighty_nineteenths]
  norm_num

private lemma thirteenth_gapSqrt_forty_seventysevenths :
    Real.sqrt ((40 / 77 : ℝ) ^ 2 + 40 / 77 + 1) = 103 / 77 := by
  rw [show (40 / 77 : ℝ) ^ 2 + 40 / 77 + 1 = (103 / 77) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact thirteenth derivative at the fresh Eisenstein root ratio `40/77`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_forty_seventysevenths :
    middleCubicNormalizedGapThirteenthDeriv (40 / 77) =
      -939500366479413652694481942150288136458483657949280362415725948141536640682917519857875 / 73360833815311058042686235716857549263791485153281662856131177250063983654907904 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  rw [thirteenth_gapSqrt_forty_seventysevenths]
  norm_num

private lemma thirteenth_gapSqrt_seventyseven_fortieths :
    Real.sqrt ((77 / 40 : ℝ) ^ 2 + 77 / 40 + 1) = 103 / 40 := by
  rw [show (77 / 40 : ℝ) ^ 2 + 77 / 40 + 1 = (103 / 40) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact thirteenth derivative at the fresh Eisenstein root ratio `77/40`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_seventyseven_fortieths :
    middleCubicNormalizedGapThirteenthDeriv (77 / 40) =
      -29213066763533749469572625814473701773394789283998226821005967360000000000000000 / 17910359818191176279952694266810925113230343055000405970735150695816402259499 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  rw [thirteenth_gapSqrt_seventyseven_fortieths]
  norm_num

private lemma thirteenth_gapSqrt_twohundredsixtyone_nineteenths :
    Real.sqrt ((261 / 19 : ℝ) ^ 2 + 261 / 19 + 1) = 271 / 19 := by
  rw [show (261 / 19 : ℝ) ^ 2 + 261 / 19 + 1 = (271 / 19) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact thirteenth derivative at the fresh Eisenstein root ratio `261/19`. -/
theorem middleCubicNormalizedGapThirteenthDeriv_twohundredsixtyone_nineteenths :
    middleCubicNormalizedGapThirteenthDeriv (261 / 19) =
      3250883253354102959641585506727298236303749338929716534272345921569853338552767543 / 338904011645443003190000794399122552798739042303178477793536966451080806793216000000000000 := by
  unfold middleCubicNormalizedGapThirteenthDeriv
  rw [thirteenth_gapSqrt_twohundredsixtyone_nineteenths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives


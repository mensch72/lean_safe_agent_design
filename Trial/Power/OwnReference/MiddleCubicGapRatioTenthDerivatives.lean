import Trial.Power.OwnReference.MiddleCubicGapRatioNinthDerivatives

/-!
# Tenth-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap
`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`, this file proves the
explicit tenth derivative

`g^(10)(r) = 4725 * N(r) / (512 * (1+r)^11 * (r^2+r+1)^9 * sqrt (r^2+r+1))`,

where `N` is the degree-nineteen polynomial defined below. Exact shifted
polynomial certificates show that the tenth derivative is positive on
`[0, 19/2]` and negative on `[39/4, infinity)`. Consequently the ninth
derivative is strictly increasing on the first interval and strictly
decreasing on the second, with the corresponding convexity/concavity
refinements for the eighth derivative. The numerator is strictly decreasing
on `[19/2, infinity)`, so the tenth derivative has a unique zero in
`(19/2, 39/4)`. Exact values are recorded at `0`, `1`, and the fresh
Eisenstein ratios `17/63`, `63/17`, `40/51`, and `51/40`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTenthDerivatives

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

/-- The explicit tenth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapTenthDeriv (r : ℝ) : ℝ :=
  4725 * (-131072 * r ^ 19 -
      163840 * r ^ 18 +
      5898240 * r ^ 17 +
      47013888 * r ^ 16 +
      191182848 * r ^ 15 +
      512414208 * r ^ 14 +
      985883136 * r ^ 13 +
      1420654944 * r ^ 12 +
      1578114036 * r ^ 11 +
      1400703469 * r ^ 10 +
      1062747026 * r ^ 9 +
      768913845 * r ^ 8 +
      571168560 * r ^ 7 +
      411970266 * r ^ 6 +
      257201628 * r ^ 5 +
      128436210 * r ^ 4 +
      49007532 * r ^ 3 +
      13715673 * r ^ 2 +
      2592706 * r +
      268121) /
    (512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma tenth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_tenth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_tenth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_tenth_gapRadicand r).sqrt (tenth_gapRadicand_pos r).ne'

private noncomputable def tenthNinthNumPolynomial : Polynomial ℝ :=
  Polynomial.C (32768) * Polynomial.X ^ 17 +
    Polynomial.C (32768) * Polynomial.X ^ 16 +
    Polynomial.C (-1196032) * Polynomial.X ^ 15 +
    Polynomial.C (-8458240) * Polynomial.X ^ 14 +
    Polynomial.C (-30553600) * Polynomial.X ^ 13 +
    Polynomial.C (-72604672) * Polynomial.X ^ 12 +
    Polynomial.C (-123582592) * Polynomial.X ^ 11 +
    Polynomial.C (-157634992) * Polynomial.X ^ 10 +
    Polynomial.C (-155874325) * Polynomial.X ^ 9 +
    Polynomial.C (-124727315) * Polynomial.X ^ 8 +
    Polynomial.C (-86154884) * Polynomial.X ^ 7 +
    Polynomial.C (-55285964) * Polynomial.X ^ 6 +
    Polynomial.C (-33582854) * Polynomial.X ^ 5 +
    Polynomial.C (-18142970) * Polynomial.X ^ 4 +
    Polynomial.C (-7930580) * Polynomial.X ^ 3 +
    Polynomial.C (-2582060) * Polynomial.X ^ 2 +
    Polynomial.C (-562445) * Polynomial.X ^ 1 +
    Polynomial.C (-66635)

private lemma tenth_ninthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 945 * (32768 * x ^ 17 +
        32768 * x ^ 16 -
        1196032 * x ^ 15 -
        8458240 * x ^ 14 -
        30553600 * x ^ 13 -
        72604672 * x ^ 12 -
        123582592 * x ^ 11 -
        157634992 * x ^ 10 -
        155874325 * x ^ 9 -
        124727315 * x ^ 8 -
        86154884 * x ^ 7 -
        55285964 * x ^ 6 -
        33582854 * x ^ 5 -
        18142970 * x ^ 4 -
        7930580 * x ^ 3 -
        2582060 * x ^ 2 -
        562445 * x -
        66635))
      (945 * (557056 * r ^ 16 +
        524288 * r ^ 15 -
        17940480 * r ^ 14 -
        118415360 * r ^ 13 -
        397196800 * r ^ 12 -
        871256064 * r ^ 11 -
        1359408512 * r ^ 10 -
        1576349920 * r ^ 9 -
        1402868925 * r ^ 8 -
        997818520 * r ^ 7 -
        603084188 * r ^ 6 -
        331715784 * r ^ 5 -
        167914270 * r ^ 4 -
        72571880 * r ^ 3 -
        23791740 * r ^ 2 -
        5164120 * r -
        562445)) r := by
  have h := (tenthNinthNumPolynomial.hasDerivAt r).const_mul 945
  have hfun : (fun x : ℝ => 945 * tenthNinthNumPolynomial.eval x) =
      (fun x : ℝ => 945 * (32768 * x ^ 17 +
        32768 * x ^ 16 -
        1196032 * x ^ 15 -
        8458240 * x ^ 14 -
        30553600 * x ^ 13 -
        72604672 * x ^ 12 -
        123582592 * x ^ 11 -
        157634992 * x ^ 10 -
        155874325 * x ^ 9 -
        124727315 * x ^ 8 -
        86154884 * x ^ 7 -
        55285964 * x ^ 6 -
        33582854 * x ^ 5 -
        18142970 * x ^ 4 -
        7930580 * x ^ 3 -
        2582060 * x ^ 2 -
        562445 * x -
        66635)) := by
    funext x
    simp [tenthNinthNumPolynomial] ; ring
  rw [hfun] at h
  convert h using 1
  simp [tenthNinthNumPolynomial]
  ring

private lemma tenth_ninthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 256 * (1 + x) ^ 10 * (x ^ 2 + x + 1) ^ 8 *
        Real.sqrt (x ^ 2 + x + 1))
      (256 * ((10 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 8 +
          (1 + r) ^ 10 * (8 * (r ^ 2 + r + 1) ^ 7 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        256 * ((1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow10 : HasDerivAt (fun x : ℝ => (1 + x) ^ 10) (10 * (1 + r) ^ 9) r := by
    convert hone.pow 10 using 1
    norm_num
  have hQ := hasDerivAt_tenth_gapRadicand r
  have hQ8 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 8)
      (8 * (r ^ 2 + r + 1) ^ 7 * (2 * r + 1)) r := by
    convert hQ.pow 8 using 1
  have hsqrt := hasDerivAt_tenth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 10 * (x ^ 2 + x + 1) ^ 8)
      (10 * (1 + r) ^ 9 * (r ^ 2 + r + 1) ^ 8 +
        (1 + r) ^ 10 * (8 * (r ^ 2 + r + 1) ^ 7 * (2 * r + 1))) r :=
    hpow10.mul hQ8
  have h := (hprod.const_mul 256).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit ninth-derivative function has the stated tenth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapNinthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapNinthDeriv
      (middleCubicNormalizedGapTenthDeriv r) r := by
  have hN := tenth_ninthNumerator_hasDerivAt r
  have hD := tenth_ninthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (tenth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      256 * (1 + r) ^ 10 * (r ^ 2 + r + 1) ^ 8 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapNinthDeriv middleCubicNormalizedGapTenthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (tenth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit ninth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapNinthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapNinthDeriv r =
      middleCubicNormalizedGapTenthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapNinthDeriv hr).deriv

/-- The genuine tenth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio))))))))))
      (middleCubicNormalizedGapTenthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapNinthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The tenth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (deriv (middleCubicNormalizedGapOfRatio)))))))))) r =
      middleCubicNormalizedGapTenthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private def tenthNumPoly (r : ℝ) : ℝ :=
  -131072 * r ^ 19 -
    163840 * r ^ 18 +
    5898240 * r ^ 17 +
    47013888 * r ^ 16 +
    191182848 * r ^ 15 +
    512414208 * r ^ 14 +
    985883136 * r ^ 13 +
    1420654944 * r ^ 12 +
    1578114036 * r ^ 11 +
    1400703469 * r ^ 10 +
    1062747026 * r ^ 9 +
    768913845 * r ^ 8 +
    571168560 * r ^ 7 +
    411970266 * r ^ 6 +
    257201628 * r ^ 5 +
    128436210 * r ^ 4 +
    49007532 * r ^ 3 +
    13715673 * r ^ 2 +
    2592706 * r +
    268121

private lemma tenthGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := tenth_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

private lemma tenth_gapNumerator_pos_of_le_19_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 19 / 2) :
    0 < tenthNumPoly r := by
  have hrep :
      tenthNumPoly r =
        (1 / 1978419655660313589123979 : ℝ) *
          (140572622848 * (19 / 2 - r) ^ 19 +
          15584463945728 * r ^ 1 * (19 / 2 - r) ^ 18 +
          905466822131712 * r ^ 2 * (19 / 2 - r) ^ 17 +
          35174173360128000 * r ^ 3 * (19 / 2 - r) ^ 16 +
          1000284013723189248 * r ^ 4 * (19 / 2 - r) ^ 15 +
          21787283033146785792 * r ^ 5 * (19 / 2 - r) ^ 14 +
          376437662406073663488 * r ^ 6 * (19 / 2 - r) ^ 13 +
          5398698561491479511040 * r ^ 7 * (19 / 2 - r) ^ 12 +
          68874969046398105888768 * r ^ 8 * (19 / 2 - r) ^ 11 +
          841067614785255830917120 * r ^ 9 * (19 / 2 - r) ^ 10 +
          9977063007024736755511808 * r ^ 10 * (19 / 2 - r) ^ 9 +
          108124329671652641690777088 * r ^ 11 * (19 / 2 - r) ^ 8 +
          990195935888143696274343936 * r ^ 12 * (19 / 2 - r) ^ 7 +
          7246153469300806110847764480 * r ^ 13 * (19 / 2 - r) ^ 6 +
          40766135643182801783872883712 * r ^ 14 * (19 / 2 - r) ^ 5 +
          169765259249325623078779708416 * r ^ 15 * (19 / 2 - r) ^ 4 +
          495459451151596466573606092800 * r ^ 16 * (19 / 2 - r) ^ 3 +
          914145819209443520526179039232 * r ^ 17 * (19 / 2 - r) ^ 2 +
          820351657167511241139110728192 * r ^ 18 * (19 / 2 - r) ^ 1 +
          6995862361007531705480304128 * r ^ 19 ) := by
    unfold tenthNumPoly
    ring
  have hc : 0 ≤ (19 / 2 : ℝ) - r := by linarith
  have hpos : 0 < tenthNumPoly r := by
    rw [hrep]
    apply mul_pos (by norm_num)
    rcases eq_or_lt_of_le hr with h0 | hrpos
    · subst r
      norm_num
    · positivity
  exact hpos

private lemma tenth_gapNumerator_neg_of_ge_39_4 {r : ℝ}
    (hr : 39 / 4 ≤ r) :
    tenthNumPoly r < 0 := by
  let s : ℝ := r - 39 / 4
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -tenthNumPoly r =
        (1 / 524288 : ℝ) *
          (22025927298316160424027348323 +
          169699291464990021609168207379 * s ^ 1 +
          259328150406307836671281371096 * s ^ 2 +
          202845753707470665614323743792 * s ^ 3 +
          101798404708668797128346360064 * s ^ 4 +
          36259119098543847534614209536 * s ^ 5 +
          9690191079564839978727899136 * s ^ 6 +
          2009709541163683975670906880 * s ^ 7 +
          330400237709165965773176832 * s ^ 8 +
          43625171078952445541875712 * s ^ 9 +
          4659203309391105784545280 * s ^ 10 +
          403367209438178137079808 * s ^ 11 +
          28236561936471218454528 * s ^ 12 +
          1586235940268270419968 * s ^ 13 +
          70535957802400088064 * s ^ 14 +
          2428075087660843008 * s ^ 15 +
          62430957419888640 * s ^ 16 +
          1129065297739776 * s ^ 17 +
          12816182411264 * s ^ 18 +
          68719476736 * s ^ 19) := by
    unfold tenthNumPoly
    dsimp [s]
    ring
  have hpos : 0 < -tenthNumPoly r := by
    rw [hrep]
    positivity
  linarith

/-- The tenth derivative is strictly positive throughout `[0, 19/2]`. -/
theorem middleCubicNormalizedGapTenthDeriv_pos_of_le_19_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 19 / 2) :
    0 < middleCubicNormalizedGapTenthDeriv r := by
  have hnum : 0 < tenthNumPoly r :=
    tenth_gapNumerator_pos_of_le_19_2 hr hrle
  unfold middleCubicNormalizedGapTenthDeriv
  change 0 < 4725 * tenthNumPoly r /
      (512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos (mul_pos (by norm_num) hnum)
    (tenthGapDenominator_pos hr)

/-- The tenth derivative is strictly negative throughout `[39/4, infinity)`. -/
theorem middleCubicNormalizedGapTenthDeriv_neg_of_ge_39_4 {r : ℝ}
    (hr : 39 / 4 ≤ r) :
    middleCubicNormalizedGapTenthDeriv r < 0 := by
  have hnum : tenthNumPoly r < 0 :=
    tenth_gapNumerator_neg_of_ge_39_4 hr
  unfold middleCubicNormalizedGapTenthDeriv
  change 4725 * tenthNumPoly r /
      (512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (tenthGapDenominator_pos (by linarith))

/-- The ninth derivative is strictly increasing on `[0, 19/2]`. -/
theorem middleCubicNormalizedGapNinthDeriv_strictMonoOn_Icc_zero_19_2 :
    StrictMonoOn middleCubicNormalizedGapNinthDeriv (Icc 0 (19 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapTenthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapTenthDeriv_pos_of_le_19_2 hx.1.le hx.2.le

/-- The ninth derivative is strictly decreasing on `[39/4, infinity)`. -/
theorem middleCubicNormalizedGapNinthDeriv_strictAntiOn_Ici_39_4 :
    StrictAntiOn middleCubicNormalizedGapNinthDeriv (Ici (39 / 4)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapTenthDeriv) ?_ ?_ ?_
  · intro x hx
    change 39 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 39 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 39 / 4 < x at hx
    exact middleCubicNormalizedGapTenthDeriv_neg_of_ge_39_4 hx.le

/-- The eighth derivative is convex on `[0, 19/2]`. -/
theorem middleCubicNormalizedGapEighthDeriv_convexOn_Icc_zero_19_2 :
    ConvexOn ℝ (Icc 0 (19 / 2)) middleCubicNormalizedGapEighthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapNinthDeriv)
    (f'' := middleCubicNormalizedGapTenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapTenthDeriv_pos_of_le_19_2 hx.1.le hx.2.le).le

/-- The eighth derivative is concave on `[39/4, infinity)`. -/
theorem middleCubicNormalizedGapEighthDeriv_concaveOn_Ici_39_4 :
    ConcaveOn ℝ (Ici (39 / 4)) middleCubicNormalizedGapEighthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapNinthDeriv)
    (f'' := middleCubicNormalizedGapTenthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 39 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv
      (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 39 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapEighthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 39 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapNinthDeriv
      (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 39 / 4 < x at hx
    exact (middleCubicNormalizedGapTenthDeriv_neg_of_ge_39_4 hx.le).le

private def tenthNumPolyDeriv (r : ℝ) : ℝ :=
  -2490368 * r ^ 18 -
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
    2592706

private noncomputable def tenthGapNumPolynomial : Polynomial ℝ :=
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

private lemma tenth_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt tenthNumPoly (tenthNumPolyDeriv r) r := by
  have h := tenthGapNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => tenthGapNumPolynomial.eval x) = tenthNumPoly := by
    funext x
    simp [tenthGapNumPolynomial, tenthNumPoly] ; ring
  rw [hfun] at h
  convert h using 1
  simp [tenthGapNumPolynomial, tenthNumPolyDeriv]
  ring

private lemma tenth_gapNumeratorDeriv_neg_of_ge_19_2 {r : ℝ}
    (hr : 19 / 2 ≤ r) :
    tenthNumPolyDeriv r < 0 := by
  let s : ℝ := r - 19 / 2
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -tenthNumPolyDeriv r =
        (1 / 128 : ℝ) *
          (17666279613187914749562730 +
          68472404919459135313910373 * s ^ 1 +
          88578128511072340762338450 * s ^ 2 +
          63032428614262556366780304 * s ^ 3 +
          29410211632943437750093920 * s ^ 4 +
          9811212865830820172395872 * s ^ 5 +
          2458935374905586420996544 * s ^ 6 +
          477266281593637222338816 * s ^ 7 +
          73105158107180331297792 * s ^ 8 +
          8934569375715870444800 * s ^ 9 +
          875493475713725096448 * s ^ 10 +
          68747002073233145856 * s ^ 11 +
          4299770470696157184 * s ^ 12 +
          211528052485521408 * s ^ 13 +
          8011911427522560 * s ^ 14 +
          225601344503808 * s ^ 15 +
          4449745502208 * s ^ 16 +
          54886662144 * s ^ 17 +
          318767104 * s ^ 18) := by
    unfold tenthNumPolyDeriv
    dsimp [s]
    ring
  have hpos : 0 < -tenthNumPolyDeriv r := by
    rw [hrep]
    positivity
  linarith

private lemma tenth_gapNumerator_strictAntiOn_Ici_19_2 :
    StrictAntiOn tenthNumPoly (Ici (19 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := tenthNumPolyDeriv) ?_ ?_ ?_
  · intro x hx
    exact (tenth_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (tenth_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 19 / 2 < x at hx
    exact tenth_gapNumeratorDeriv_neg_of_ge_19_2 hx.le

private lemma tenthDeriv_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapTenthDeriv r = 0 ↔ tenthNumPoly r = 0 := by
  constructor
  · intro h
    unfold middleCubicNormalizedGapTenthDeriv at h
    change 4725 * tenthNumPoly r /
      (512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
        Real.sqrt (r ^ 2 + r + 1)) = 0 at h
    rcases (div_eq_zero_iff).mp h with hnum | hden
    · rcases mul_eq_zero.mp hnum with h4725 | hN
      · norm_num at h4725
      · exact hN
    · exact absurd hden (tenthGapDenominator_pos hr).ne'
  · intro h
    unfold middleCubicNormalizedGapTenthDeriv
    change 4725 * tenthNumPoly r /
      (512 * (1 + r) ^ 11 * (r ^ 2 + r + 1) ^ 9 *
        Real.sqrt (r ^ 2 + r + 1)) = 0
    rw [h]
    simp

/-- The tenth derivative has exactly one zero in `(19/2, 39/4)`. -/
theorem existsUnique_middleCubicNormalizedGapTenthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (19 / 2) (39 / 4) ∧
      middleCubicNormalizedGapTenthDeriv r = 0 := by
  have ha : (19 / 2 : ℝ) ≤ 39 / 4 := by norm_num
  have hcont : ContinuousOn (fun x => -tenthNumPoly x) (Icc (19 / 2) (39 / 4)) := by
    intro x hx
    exact (tenth_gapNumerator_hasDerivAt x).neg.continuousAt.continuousWithinAt
  have hfa : -tenthNumPoly (19 / 2) < 0 := by
    have h := tenth_gapNumerator_pos_of_le_19_2 (r := (19 / 2 : ℝ)) (by norm_num) le_rfl
    linarith
  have hfb : 0 < -tenthNumPoly (39 / 4) := by
    have h := tenth_gapNumerator_neg_of_ge_39_4 (r := (39 / 4 : ℝ)) le_rfl
    linarith
  have hmem : (0 : ℝ) ∈ Ioo (-tenthNumPoly (19 / 2))
      (-tenthNumPoly (39 / 4)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxN : tenthNumPoly x = 0 := by
    dsimp at hxval
    linarith
  have hxzero : middleCubicNormalizedGapTenthDeriv x = 0 :=
    (tenthDeriv_eq_zero_iff (by linarith [hxmem.1])).mpr hxN
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hyN : tenthNumPoly y = 0 :=
    (tenthDeriv_eq_zero_iff (by linarith [hy.1.1])).mp hy.2
  have hmono := tenth_gapNumerator_strictAntiOn_Ici_19_2
  have hxI : x ∈ Ici (19 / 2) := hxmem.1.le
  have hyI : y ∈ Ici (19 / 2) := hy.1.1.le
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyN, hxN] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxN, hyN] at h
    exact absurd h (lt_irrefl 0)

private lemma tenth_gapSqrt_seventeen_sixtythirds :
    Real.sqrt ((17 / 63 : ℝ) ^ 2 + 17 / 63 + 1) =
      73 / 63 := by
  rw [show (17 / 63 : ℝ) ^ 2 + 17 / 63 + 1 =
    (73 / 63) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma tenth_gapSqrt_sixtythree_seventeenths :
    Real.sqrt ((63 / 17 : ℝ) ^ 2 + 63 / 17 + 1) =
      73 / 17 := by
  rw [show (63 / 17 : ℝ) ^ 2 + 63 / 17 + 1 =
    (73 / 17) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma tenth_gapSqrt_forty_fiftyfirsts :
    Real.sqrt ((40 / 51 : ℝ) ^ 2 + 40 / 51 + 1) =
      79 / 51 := by
  rw [show (40 / 51 : ℝ) ^ 2 + 40 / 51 + 1 =
    (79 / 51) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma tenth_gapSqrt_fiftyone_fortieths :
    Real.sqrt ((51 / 40 : ℝ) ^ 2 + 51 / 40 + 1) =
      79 / 40 := by
  rw [show (51 / 40 : ℝ) ^ 2 + 51 / 40 + 1 =
    (79 / 40) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact tenth derivative at `0`. -/
theorem middleCubicNormalizedGapTenthDeriv_zero :
    middleCubicNormalizedGapTenthDeriv 0 = 1266871725/512 := by
  unfold middleCubicNormalizedGapTenthDeriv
  norm_num

/-- Exact tenth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapTenthDeriv_one :
    middleCubicNormalizedGapTenthDeriv 1 = 6616225 * Real.sqrt 3 / 9216 := by
  unfold middleCubicNormalizedGapTenthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- Exact tenth derivative at the fresh Eisenstein root ratio `17/63`. -/
theorem middleCubicNormalizedGapTenthDeriv_seventeen_sixtythirds :
    middleCubicNormalizedGapTenthDeriv (17 / 63) =
      2914272131791313717936419428198186950507294550322098460341/16979082930634022041658834465717913772883968000000000 := by
  unfold middleCubicNormalizedGapTenthDeriv
  rw [tenth_gapSqrt_seventeen_sixtythirds]
  norm_num

/-- Exact tenth derivative at the fresh Eisenstein root ratio `63/17`. -/
theorem middleCubicNormalizedGapTenthDeriv_sixtythree_seventeenths :
    middleCubicNormalizedGapTenthDeriv (63 / 17) =
      1335847925265968613030870077304192806204016932318181/16979082930634022041658834465717913772883968000000000 := by
  unfold middleCubicNormalizedGapTenthDeriv
  rw [tenth_gapSqrt_sixtythree_seventeenths]
  norm_num

/-- Exact tenth derivative at the fresh Eisenstein root ratio `40/51`. -/
theorem middleCubicNormalizedGapTenthDeriv_forty_fiftyfirsts :
    middleCubicNormalizedGapTenthDeriv (40 / 51) =
      1096983056659965493887832431033346151409194396277427209719508675/294131793434995370563503381094893920630577562774621342897664 := by
  unfold middleCubicNormalizedGapTenthDeriv
  rw [tenth_gapSqrt_forty_fiftyfirsts]
  norm_num

/-- Exact tenth derivative at the fresh Eisenstein root ratio `51/40`. -/
theorem middleCubicNormalizedGapTenthDeriv_fiftyone_fortieths :
    middleCubicNormalizedGapTenthDeriv (51 / 40) =
      204505136186691259988853754086151992137094266880000000000000/574476159052725333131842541200964688731596802294182310347 := by
  unfold middleCubicNormalizedGapTenthDeriv
  rw [tenth_gapSqrt_fiftyone_fortieths]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioTenthDerivatives

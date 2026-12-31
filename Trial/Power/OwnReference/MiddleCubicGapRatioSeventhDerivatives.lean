import Trial.Power.OwnReference.MiddleCubicGapRatioSixthDerivatives

/-!
# Seventh-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
seventh derivative

`g^(7)(r) = 105 * (1024 r^13 + 512 r^12 - 22656 r^11 - 119872 r^10
  - 323000 r^9 - 567852 r^8 - 705759 r^7 - 651639 r^6 - 462711 r^5
  - 262927 r^4 - 122021 r^3 - 45789 r^2 - 12365 r - 1969) /
  (64 (1 + r)^8 (r^2 + r + 1)^6 sqrt (r^2 + r + 1))`.

The degree-thirteen numerator has rational sign certificates: it is negative
on `[0, 13/2]` and positive on `[27/4, ∞)`.  Consequently the sixth derivative
is strictly decreasing on `[0, 13/2]` and strictly increasing on `[27/4, ∞)`,
the fifth derivative is concave on `[0, 13/2]` and convex on `[27/4, ∞)`, and
the seventh derivative has a unique zero in `(13/2, 27/4)` (the unique minimum
of the sixth derivative).  We also record exact seventh-derivative values at
`0`, `1`, and the fresh Eisenstein ratios `5/16`, `16/5`, `11/24`, `24/11`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventhDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixthDerivatives

/-- The explicit seventh derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapSeventhDeriv (r : ℝ) : ℝ :=
  105 * (1024 * r ^ 13 + 512 * r ^ 12 - 22656 * r ^ 11 - 119872 * r ^ 10 -
      323000 * r ^ 9 - 567852 * r ^ 8 - 705759 * r ^ 7 - 651639 * r ^ 6 -
      462711 * r ^ 5 - 262927 * r ^ 4 - 122021 * r ^ 3 - 45789 * r ^ 2 -
      12365 * r - 1969) /
    (64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
      Real.sqrt (r ^ 2 + r + 1))

private lemma seventh_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_seventh_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_seventh_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_seventh_gapRadicand r).sqrt (seventh_gapRadicand_pos r).ne'

private lemma seventh_sixthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 15 * (-512 * x ^ 11 - 128 * x ^ 10 + 8320 * x ^ 9 +
        36720 * x ^ 8 + 81780 * x ^ 7 + 117831 * x ^ 6 + 117810 * x ^ 5 +
        85989 * x ^ 4 + 46608 * x ^ 3 + 19169 * x ^ 2 + 5546 * x + 995))
      (15 * (-5632 * r ^ 10 - 1280 * r ^ 9 + 74880 * r ^ 8 + 293760 * r ^ 7 +
        572460 * r ^ 6 + 706986 * r ^ 5 + 589050 * r ^ 4 + 343956 * r ^ 3 +
        139824 * r ^ 2 + 38338 * r + 5546)) r := by
  have h11 : HasDerivAt (fun x : ℝ => x ^ 11) (11 * r ^ 10) r := by
    simpa using hasDerivAt_pow 11 r
  have h10 : HasDerivAt (fun x : ℝ => x ^ 10) (10 * r ^ 9) r := by
    simpa using hasDerivAt_pow 10 r
  have h9 : HasDerivAt (fun x : ℝ => x ^ 9) (9 * r ^ 8) r := by
    simpa using hasDerivAt_pow 9 r
  have h8 : HasDerivAt (fun x : ℝ => x ^ 8) (8 * r ^ 7) r := by
    simpa using hasDerivAt_pow 8 r
  have h7 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * r ^ 6) r := by
    simpa using hasDerivAt_pow 7 r
  have h6 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * r ^ 5) r := by
    simpa using hasDerivAt_pow 6 r
  have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * r ^ 4) r := by
    simpa using hasDerivAt_pow 5 r
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have ha := (h11.const_mul (-512)).sub (h10.const_mul 128)
  have hb := ha.add (h9.const_mul 8320)
  have hc := hb.add (h8.const_mul 36720)
  have hd := hc.add (h7.const_mul 81780)
  have he := hd.add (h6.const_mul 117831)
  have hf := he.add (h5.const_mul 117810)
  have hg := hf.add (h4.const_mul 85989)
  have hh := hg.add (h3.const_mul 46608)
  have hi := hh.add (h2.const_mul 19169)
  have hj := hi.add (h1.const_mul 5546)
  have h := hj.add_const 995
  have h15 := h.const_mul 15
  convert h15 using 1
  ring

private lemma seventh_sixthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 32 * (1 + x) ^ 7 * (x ^ 2 + x + 1) ^ 5 *
        Real.sqrt (x ^ 2 + x + 1))
      (32 * ((7 * (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 5 +
          (1 + r) ^ 7 * (5 * (r ^ 2 + r + 1) ^ 4 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1)) +
        32 * ((1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 5 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow7 : HasDerivAt (fun x : ℝ => (1 + x) ^ 7) (7 * (1 + r) ^ 6) r := by
    convert hone.pow 7 using 1
    norm_num
  have hQ := hasDerivAt_seventh_gapRadicand r
  have hQ5 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 5)
      (5 * (r ^ 2 + r + 1) ^ 4 * (2 * r + 1)) r := by
    convert hQ.pow 5 using 1
  have hsqrt := hasDerivAt_seventh_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 7 * (x ^ 2 + x + 1) ^ 5)
      (7 * (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 5 +
        (1 + r) ^ 7 * (5 * (r ^ 2 + r + 1) ^ 4 * (2 * r + 1))) r :=
    hpow7.mul hQ5
  have h := (hprod.const_mul 32).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit sixth-derivative function has the stated seventh derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapSixthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapSixthDeriv
      (middleCubicNormalizedGapSeventhDeriv r) r := by
  have hN := seventh_sixthNumerator_hasDerivAt r
  have hD := seventh_sixthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (seventh_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      32 * (1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 5 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapSixthDeriv middleCubicNormalizedGapSeventhDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (seventh_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit sixth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapSixthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapSixthDeriv r =
      middleCubicNormalizedGapSeventhDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapSixthDeriv hr).deriv

/-- The genuine seventh derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))))))
      (middleCubicNormalizedGapSeventhDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapSixthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The seventh derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))))) r =
      middleCubicNormalizedGapSeventhDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private def seventhNumPoly (r : ℝ) : ℝ :=
  1024 * r ^ 13 + 512 * r ^ 12 - 22656 * r ^ 11 - 119872 * r ^ 10 -
    323000 * r ^ 9 - 567852 * r ^ 8 - 705759 * r ^ 7 - 651639 * r ^ 6 -
    462711 * r ^ 5 - 262927 * r ^ 4 - 122021 * r ^ 3 - 45789 * r ^ 2 -
    12365 * r - 1969

private lemma seventh_gapNumerator_neg_of_le_13_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 13 / 2) :
    seventhNumPoly r < 0 := by
  have hrep :
      -seventhNumPoly r =
        (1 / 302875106592253 : ℝ) *
          (16130048 * (13 / 2 - r) ^ 13 +
            868102144 * r * (13 / 2 - r) ^ 12 +
            25007204352 * r ^ 2 * (13 / 2 - r) ^ 11 +
            496911760384 * r ^ 3 * (13 / 2 - r) ^ 10 +
            7618013371904 * r ^ 4 * (13 / 2 - r) ^ 9 +
            93899475621120 * r ^ 5 * (13 / 2 - r) ^ 8 +
            931587349839744 * r ^ 6 * (13 / 2 - r) ^ 7 +
            7272527825239872 * r ^ 7 * (13 / 2 - r) ^ 6 +
            43307527051661184 * r ^ 8 * (13 / 2 - r) ^ 5 +
            189149717005322944 * r ^ 9 * (13 / 2 - r) ^ 4 +
            573245728947821696 * r ^ 10 * (13 / 2 - r) ^ 3 +
            1088426337339806400 * r ^ 11 * (13 / 2 - r) ^ 2 +
            1011120874866786944 * r ^ 12 * (13 / 2 - r) +
            33526272676495936 * r ^ 13) := by
    unfold seventhNumPoly
    ring
  have hc : 0 ≤ (13 / 2 : ℝ) - r := by linarith
  have hsum :
      0 < 16130048 * (13 / 2 - r) ^ 13 +
        868102144 * r * (13 / 2 - r) ^ 12 +
        25007204352 * r ^ 2 * (13 / 2 - r) ^ 11 +
        496911760384 * r ^ 3 * (13 / 2 - r) ^ 10 +
        7618013371904 * r ^ 4 * (13 / 2 - r) ^ 9 +
        93899475621120 * r ^ 5 * (13 / 2 - r) ^ 8 +
        931587349839744 * r ^ 6 * (13 / 2 - r) ^ 7 +
        7272527825239872 * r ^ 7 * (13 / 2 - r) ^ 6 +
        43307527051661184 * r ^ 8 * (13 / 2 - r) ^ 5 +
        189149717005322944 * r ^ 9 * (13 / 2 - r) ^ 4 +
        573245728947821696 * r ^ 10 * (13 / 2 - r) ^ 3 +
        1088426337339806400 * r ^ 11 * (13 / 2 - r) ^ 2 +
        1011120874866786944 * r ^ 12 * (13 / 2 - r) +
        33526272676495936 * r ^ 13 := by
    rcases eq_or_lt_of_le hr with h0 | hpos
    · subst r
      norm_num
    · positivity
  have hneg : 0 < -seventhNumPoly r := by
    rw [hrep]
    exact mul_pos (by norm_num) hsum
  linarith

private lemma seventh_gapNumerator_pos_of_ge_27_4 {r : ℝ}
    (hr : 27 / 4 ≤ r) :
    0 < seventhNumPoly r := by
  let s : ℝ := r - 27 / 4
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      seventhNumPoly r =
        (1 / 65536 : ℝ) *
          (32122866823264121 +
            1800739757623255828 * s +
            2873401526844505920 * s ^ 2 +
            2124680950670202880 * s ^ 3 +
            955190311870423808 * s ^ 4 +
            290330279168437248 * s ^ 5 +
            62822042008829952 * s ^ 6 +
            9920820081524736 * s ^ 7 +
            1151960397053952 * s ^ 8 +
            97607644610560 * s ^ 9 +
            5885589979136 * s ^ 10 +
            239729639424 * s ^ 11 +
            5922357248 * s ^ 12 +
            67108864 * s ^ 13) := by
    unfold seventhNumPoly
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma seventhGapDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := seventh_gapRadicand_pos r
  have hsqrt := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

/-- A rational seventh-order sign certificate: the seventh derivative is
strictly negative throughout `[0, 13/2]`. -/
theorem middleCubicNormalizedGapSeventhDeriv_neg_of_le_13_2 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 13 / 2) :
    middleCubicNormalizedGapSeventhDeriv r < 0 := by
  have hnum : seventhNumPoly r < 0 :=
    seventh_gapNumerator_neg_of_le_13_2 hr hrle
  unfold middleCubicNormalizedGapSeventhDeriv
  change 105 * seventhNumPoly r /
      (64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (seventhGapDenominator_pos hr)

/-- A rational seventh-order sign certificate: the seventh derivative is
strictly positive throughout `[27/4, ∞)`. -/
theorem middleCubicNormalizedGapSeventhDeriv_pos_of_ge_27_4 {r : ℝ}
    (hr : 27 / 4 ≤ r) :
    0 < middleCubicNormalizedGapSeventhDeriv r := by
  have hnum : 0 < seventhNumPoly r :=
    seventh_gapNumerator_pos_of_ge_27_4 hr
  unfold middleCubicNormalizedGapSeventhDeriv
  change 0 < 105 * seventhNumPoly r /
      (64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos
    (mul_pos (by norm_num) hnum)
    (seventhGapDenominator_pos (by linarith))

/-- The sixth derivative of the normalized gap is strictly decreasing on
`[0, 13/2]`. -/
theorem middleCubicNormalizedGapSixthDeriv_strictAntiOn_Icc_zero_13_2 :
    StrictAntiOn middleCubicNormalizedGapSixthDeriv (Icc 0 (13 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSeventhDeriv_neg_of_le_13_2 hx.1.le hx.2.le

/-- The sixth derivative of the normalized gap is strictly increasing on
`[27/4, ∞)`. -/
theorem middleCubicNormalizedGapSixthDeriv_strictMonoOn_Ici_27_4 :
    StrictMonoOn middleCubicNormalizedGapSixthDeriv (Ici (27 / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_
  · intro x hx
    change 27 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 27 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 27 / 4 < x at hx
    exact middleCubicNormalizedGapSeventhDeriv_pos_of_ge_27_4 hx.le

/-- The fifth derivative of the normalized gap is concave on `[0, 13/2]`. -/
theorem middleCubicNormalizedGapFifthDeriv_concaveOn_Icc_zero_13_2 :
    ConcaveOn ℝ (Icc 0 (13 / 2)) middleCubicNormalizedGapFifthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixthDeriv)
    (f'' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSeventhDeriv_neg_of_le_13_2 hx.1.le hx.2.le).le

/-- The fifth derivative of the normalized gap is convex on `[27/4, ∞)`. -/
theorem middleCubicNormalizedGapFifthDeriv_convexOn_Ici_27_4 :
    ConvexOn ℝ (Ici (27 / 4)) middleCubicNormalizedGapFifthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixthDeriv)
    (f'' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 27 / 4 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 27 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 27 / 4 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 27 / 4 < x at hx
    exact (middleCubicNormalizedGapSeventhDeriv_pos_of_ge_27_4 hx.le).le

private noncomputable def seventhNumPolynomial : Polynomial ℝ :=
  Polynomial.C 1024 * Polynomial.X ^ 13 + Polynomial.C 512 * Polynomial.X ^ 12 -
    Polynomial.C 22656 * Polynomial.X ^ 11 - Polynomial.C 119872 * Polynomial.X ^ 10 -
    Polynomial.C 323000 * Polynomial.X ^ 9 - Polynomial.C 567852 * Polynomial.X ^ 8 -
    Polynomial.C 705759 * Polynomial.X ^ 7 - Polynomial.C 651639 * Polynomial.X ^ 6 -
    Polynomial.C 462711 * Polynomial.X ^ 5 - Polynomial.C 262927 * Polynomial.X ^ 4 -
    Polynomial.C 122021 * Polynomial.X ^ 3 - Polynomial.C 45789 * Polynomial.X ^ 2 -
    Polynomial.C 12365 * Polynomial.X - Polynomial.C 1969

private lemma seventh_gapNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt seventhNumPoly
      (13312 * r ^ 12 + 6144 * r ^ 11 - 249216 * r ^ 10 - 1198720 * r ^ 9 -
        2907000 * r ^ 8 - 4542816 * r ^ 7 - 4940313 * r ^ 6 -
        3909834 * r ^ 5 - 2313555 * r ^ 4 - 1051708 * r ^ 3 -
        366063 * r ^ 2 - 91578 * r - 12365) r := by
  have h := seventhNumPolynomial.hasDerivAt r
  have hfun : (fun x : ℝ => seventhNumPolynomial.eval x) = seventhNumPoly := by
    funext x
    simp [seventhNumPolynomial, seventhNumPoly]
  rw [hfun] at h
  convert h using 1
  simp [seventhNumPolynomial]
  ring

private lemma seventh_gapNumeratorDeriv_pos_of_ge_13_2 {r : ℝ}
    (hr : 13 / 2 ≤ r) :
    0 < 13312 * r ^ 12 + 6144 * r ^ 11 - 249216 * r ^ 10 -
      1198720 * r ^ 9 - 2907000 * r ^ 8 - 4542816 * r ^ 7 -
      4940313 * r ^ 6 - 3909834 * r ^ 5 - 2313555 * r ^ 4 -
      1051708 * r ^ 3 - 366063 * r ^ 2 - 91578 * r - 12365 := by
  let s : ℝ := r - 13 / 2
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      13312 * r ^ 12 + 6144 * r ^ 11 - 249216 * r ^ 10 -
        1198720 * r ^ 9 - 2907000 * r ^ 8 - 4542816 * r ^ 7 -
        4940313 * r ^ 6 - 3909834 * r ^ 5 - 2313555 * r ^ 4 -
        1051708 * r ^ 3 - 366063 * r ^ 2 - 91578 * r - 12365 =
        (1 / 64 : ℝ) *
          (691441502490793 +
            3117594264901980 * s +
            3904132320261156 * s ^ 2 +
            2523636541538848 * s ^ 3 +
            1016391341676240 * s ^ 4 +
            277459855782336 * s ^ 5 +
            53496580433856 * s ^ 6 +
            7408513536000 * s ^ 7 +
            735623170560 * s ^ 8 +
            51274055680 * s ^ 9 +
            2387877888 * s ^ 10 +
            66846720 * s ^ 11 +
            851968 * s ^ 12) := by
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma seventh_gapNumerator_strictMonoOn_Icc :
    StrictMonoOn seventhNumPoly (Icc (13 / 2) (27 / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun r => 13312 * r ^ 12 + 6144 * r ^ 11 - 249216 * r ^ 10 -
      1198720 * r ^ 9 - 2907000 * r ^ 8 - 4542816 * r ^ 7 -
      4940313 * r ^ 6 - 3909834 * r ^ 5 - 2313555 * r ^ 4 -
      1051708 * r ^ 3 - 366063 * r ^ 2 - 91578 * r - 12365) ?_ ?_ ?_
  · intro x hx
    exact (seventh_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (seventh_gapNumerator_hasDerivAt x).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact seventh_gapNumeratorDeriv_pos_of_ge_13_2 (by linarith [hx.1])

/-- The seventh derivative of the normalized gap has exactly one zero in
`(13/2, 27/4)`, the unique minimum of the sixth derivative. -/
theorem existsUnique_middleCubicNormalizedGapSeventhDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (13 / 2) (27 / 4) ∧
      middleCubicNormalizedGapSeventhDeriv r = 0 := by
  have ha : (13 / 2 : ℝ) ≤ 27 / 4 := by norm_num
  have hcont : ContinuousOn seventhNumPoly (Icc (13 / 2) (27 / 4)) := by
    intro x hx
    exact (seventh_gapNumerator_hasDerivAt x).continuousAt.continuousWithinAt
  have hfa : seventhNumPoly (13 / 2) < 0 :=
    seventh_gapNumerator_neg_of_le_13_2 (by norm_num) le_rfl
  have hfb : 0 < seventhNumPoly (27 / 4) :=
    seventh_gapNumerator_pos_of_ge_27_4 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (seventhNumPoly (13 / 2))
      (seventhNumPoly (27 / 4)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  have hxzero : middleCubicNormalizedGapSeventhDeriv x = 0 := by
    unfold middleCubicNormalizedGapSeventhDeriv
    change 105 * seventhNumPoly x /
      (64 * (1 + x) ^ 8 * (x ^ 2 + x + 1) ^ 6 *
        Real.sqrt (x ^ 2 + x + 1)) = 0
    rw [hxval]
    simp
  refine ⟨x, ⟨hxmem, hxzero⟩, ?_⟩
  intro y hy
  have hden : 0 < 64 * (1 + y) ^ 8 * (y ^ 2 + y + 1) ^ 6 *
      Real.sqrt (y ^ 2 + y + 1) :=
    seventhGapDenominator_pos (by linarith [hy.1.1])
  have hyzeroNum : seventhNumPoly y = 0 := by
    have hyeq := hy.2
    unfold middleCubicNormalizedGapSeventhDeriv at hyeq
    change 105 * seventhNumPoly y /
      (64 * (1 + y) ^ 8 * (y ^ 2 + y + 1) ^ 6 *
        Real.sqrt (y ^ 2 + y + 1)) = 0 at hyeq
    rcases (div_eq_zero_iff).mp hyeq with hnum | hden0
    · rcases mul_eq_zero.mp hnum with h105 | hN
      · norm_num at h105
      · exact hN
    · exact absurd hden0 hden.ne'
  have hmono := seventh_gapNumerator_strictMonoOn_Icc
  have hxI : x ∈ Icc (13 / 2) (27 / 4) := ⟨hxmem.1.le, hxmem.2.le⟩
  have hyI : y ∈ Icc (13 / 2) (27 / 4) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hyzeroNum, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxval, hyzeroNum] at h
    exact absurd h (lt_irrefl 0)

private lemma seventh_gapNumerator_neg_of_lt_min {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (13 / 2) (27 / 4))
    (hNx0 : seventhNumPoly x0 = 0)
    (hr : 0 ≤ r) (hrx : r < x0) :
    seventhNumPoly r < 0 := by
  by_cases hle : r ≤ 13 / 2
  · exact seventh_gapNumerator_neg_of_le_13_2 hr hle
  · have hr13 : 13 / 2 ≤ r := by linarith
    have hrI : r ∈ Icc (13 / 2) (27 / 4) :=
      ⟨hr13, by linarith [hrx, hx0.2]⟩
    have hxI : x0 ∈ Icc (13 / 2) (27 / 4) := ⟨hx0.1.le, hx0.2.le⟩
    have hlt := seventh_gapNumerator_strictMonoOn_Icc hrI hxI hrx
    linarith

private lemma seventh_gapNumerator_pos_of_gt_min {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (13 / 2) (27 / 4))
    (hNx0 : seventhNumPoly x0 = 0)
    (hrx : x0 < r) :
    0 < seventhNumPoly r := by
  by_cases hle : 27 / 4 ≤ r
  · exact seventh_gapNumerator_pos_of_ge_27_4 hle
  · have hr27 : r ≤ 27 / 4 := by linarith
    have hxI : x0 ∈ Icc (13 / 2) (27 / 4) := ⟨hx0.1.le, hx0.2.le⟩
    have hrI : r ∈ Icc (13 / 2) (27 / 4) :=
      ⟨by linarith [hrx, hx0.1], hr27⟩
    have hlt := seventh_gapNumerator_strictMonoOn_Icc hxI hrI hrx
    linarith

private lemma seventhDeriv_neg_of_lt_min {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (13 / 2) (27 / 4))
    (hNx0 : seventhNumPoly x0 = 0)
    (hr : 0 ≤ r) (hrx : r < x0) :
    middleCubicNormalizedGapSeventhDeriv r < 0 := by
  have hnum := seventh_gapNumerator_neg_of_lt_min hx0 hNx0 hr hrx
  unfold middleCubicNormalizedGapSeventhDeriv
  change 105 * seventhNumPoly r /
      (64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
        Real.sqrt (r ^ 2 + r + 1)) < 0
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) hnum)
    (seventhGapDenominator_pos hr)

private lemma seventhDeriv_pos_of_gt_min {x0 r : ℝ}
    (hx0 : x0 ∈ Ioo (13 / 2) (27 / 4))
    (hNx0 : seventhNumPoly x0 = 0)
    (hrx : x0 < r) :
    0 < middleCubicNormalizedGapSeventhDeriv r := by
  have hnum := seventh_gapNumerator_pos_of_gt_min hx0 hNx0 hrx
  have hr0 : 0 ≤ r := by linarith [hx0.1]
  unfold middleCubicNormalizedGapSeventhDeriv
  change 0 < 105 * seventhNumPoly r /
      (64 * (1 + r) ^ 8 * (r ^ 2 + r + 1) ^ 6 *
        Real.sqrt (r ^ 2 + r + 1))
  exact div_pos
    (mul_pos (by norm_num) hnum)
    (seventhGapDenominator_pos hr0)

/-- The sixth derivative has a unique global minimum on `[0, ∞)`, attained at
the unique zero of the seventh derivative in `(13/2, 27/4)`. -/
theorem existsUnique_isMinOn_middleCubicNormalizedGapSixthDeriv :
    ∃! r : ℝ, r ∈ Ici (0 : ℝ) ∧
      IsMinOn middleCubicNormalizedGapSixthDeriv (Ici (0 : ℝ)) r := by
  obtain ⟨x0, ⟨hx0mem, hx0zero⟩, _hx0uniq⟩ :=
    existsUnique_middleCubicNormalizedGapSeventhDeriv_eq_zero
  have hx0pos : 0 < x0 := by linarith [hx0mem.1]
  have hden0 : 0 < 64 * (1 + x0) ^ 8 * (x0 ^ 2 + x0 + 1) ^ 6 *
      Real.sqrt (x0 ^ 2 + x0 + 1) :=
    seventhGapDenominator_pos hx0pos.le
  have hNx0 : seventhNumPoly x0 = 0 := by
    have hz := hx0zero
    unfold middleCubicNormalizedGapSeventhDeriv at hz
    change 105 * seventhNumPoly x0 /
      (64 * (1 + x0) ^ 8 * (x0 ^ 2 + x0 + 1) ^ 6 *
        Real.sqrt (x0 ^ 2 + x0 + 1)) = 0 at hz
    rcases (div_eq_zero_iff).mp hz with hnum | hden
    · rcases mul_eq_zero.mp hnum with h105 | hN
      · norm_num at h105
      · exact hN
    · exact absurd hden hden0.ne'
  have hanti : StrictAntiOn middleCubicNormalizedGapSixthDeriv (Icc 0 x0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (f' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv hx.1.le).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact seventhDeriv_neg_of_lt_min hx0mem hNx0 hx.1.le hx.2
  have hmono : StrictMonoOn middleCubicNormalizedGapSixthDeriv (Ici x0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
      (f' := middleCubicNormalizedGapSeventhDeriv) ?_ ?_ ?_
    · intro x hx
      change x0 ≤ x at hx
      exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv (by linarith)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      change x0 < x at hx
      exact (hasDerivAt_middleCubicNormalizedGapSixthDeriv (by linarith)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      change x0 < x at hx
      exact seventhDeriv_pos_of_gt_min hx0mem hNx0 hx
  have hmin : IsMinOn middleCubicNormalizedGapSixthDeriv (Ici (0 : ℝ)) x0 := by
    intro y hy
    change 0 ≤ y at hy
    rcases lt_trichotomy y x0 with hlt | heq | hgt
    · have hyI : y ∈ Icc 0 x0 := ⟨hy, hlt.le⟩
      have hxI : x0 ∈ Icc 0 x0 := ⟨hx0pos.le, le_rfl⟩
      exact (hanti hyI hxI hlt).le
    · subst y
      change middleCubicNormalizedGapSixthDeriv x0 ≤ middleCubicNormalizedGapSixthDeriv x0
      exact le_rfl
    · have hxI : x0 ∈ Ici x0 := by
        change x0 ≤ x0
        exact le_rfl
      have hyI : y ∈ Ici x0 := hgt.le
      exact (hmono hxI hyI hgt).le
  refine ⟨x0, ⟨hx0pos.le, hmin⟩, ?_⟩
  intro z hz
  obtain ⟨hzmem, hzmin⟩ := hz
  change 0 ≤ z at hzmem
  rcases lt_trichotomy z x0 with hlt | heq | hgt
  · have hzI : z ∈ Icc 0 x0 := ⟨hzmem, hlt.le⟩
    have hxI : x0 ∈ Icc 0 x0 := ⟨hx0pos.le, le_rfl⟩
    have hltf : middleCubicNormalizedGapSixthDeriv x0 <
        middleCubicNormalizedGapSixthDeriv z := hanti hzI hxI hlt
    have hlef : middleCubicNormalizedGapSixthDeriv z ≤
        middleCubicNormalizedGapSixthDeriv x0 := hzmin hx0pos.le
    exact absurd hlef (not_le.mpr hltf)
  · exact heq
  · have hxI : x0 ∈ Ici x0 := by
        change x0 ≤ x0
        exact le_rfl
    have hzI : z ∈ Ici x0 := hgt.le
    have hltf : middleCubicNormalizedGapSixthDeriv x0 <
        middleCubicNormalizedGapSixthDeriv z := hmono hxI hzI hgt
    have hlef : middleCubicNormalizedGapSixthDeriv z ≤
        middleCubicNormalizedGapSixthDeriv x0 := hzmin hx0pos.le
    exact absurd hlef (not_le.mpr hltf)

private lemma seventh_gapSqrt_five_sixteenths :
    Real.sqrt ((5 / 16 : ℝ) ^ 2 + 5 / 16 + 1) = 19 / 16 := by
  rw [show (5 / 16 : ℝ) ^ 2 + 5 / 16 + 1 = (19 / 16) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma seventh_gapSqrt_sixteen_fifths :
    Real.sqrt ((16 / 5 : ℝ) ^ 2 + 16 / 5 + 1) = 19 / 5 := by
  rw [show (16 / 5 : ℝ) ^ 2 + 16 / 5 + 1 = (19 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma seventh_gapSqrt_eleven_twentyfourths :
    Real.sqrt ((11 / 24 : ℝ) ^ 2 + 11 / 24 + 1) = 31 / 24 := by
  rw [show (11 / 24 : ℝ) ^ 2 + 11 / 24 + 1 = (31 / 24) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma seventh_gapSqrt_twentyfour_elevenths :
    Real.sqrt ((24 / 11 : ℝ) ^ 2 + 24 / 11 + 1) = 31 / 11 := by
  rw [show (24 / 11 : ℝ) ^ 2 + 24 / 11 + 1 = (31 / 11) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact seventh derivative at `0`. -/
theorem middleCubicNormalizedGapSeventhDeriv_zero :
    middleCubicNormalizedGapSeventhDeriv 0 = -206745 / 64 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  norm_num

/-- Exact seventh derivative at the fresh Eisenstein root ratio `5/16`. -/
theorem middleCubicNormalizedGapSeventhDeriv_five_sixteenths :
    middleCubicNormalizedGapSeventhDeriv (5 / 16) =
      -28393323445832412252791111680 / 75741146628733694961260919 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  rw [seventh_gapSqrt_five_sixteenths]
  norm_num

/-- Exact seventh derivative at the fresh Eisenstein root ratio `16/5`. -/
theorem middleCubicNormalizedGapSeventhDeriv_sixteen_fifths :
    middleCubicNormalizedGapSeventhDeriv (16 / 5) =
      -91102203899830941916015625 / 4847433384238956477520698816 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  rw [seventh_gapSqrt_sixteen_fifths]
  norm_num

/-- Exact seventh derivative at the fresh Eisenstein root ratio `11/24`. -/
theorem middleCubicNormalizedGapSeventhDeriv_eleven_twentyfourths :
    middleCubicNormalizedGapSeventhDeriv (11 / 24) =
      -273392696975539452207011897278464 /
        1571007760190373649259368203125 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  rw [seventh_gapSqrt_eleven_twentyfourths]
  norm_num

/-- Exact seventh derivative at the fresh Eisenstein root ratio `24/11`. -/
theorem middleCubicNormalizedGapSeventhDeriv_twentyfour_elevenths :
    middleCubicNormalizedGapSeventhDeriv (24 / 11) =
      -28908330836710472492546023038249 /
        100544496652183913552599565000000 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  rw [seventh_gapSqrt_twentyfour_elevenths]
  norm_num

/-- Exact seventh derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapSeventhDeriv_one :
    middleCubicNormalizedGapSeventhDeriv 1 = -1855 * Real.sqrt 3 / 192 := by
  unfold middleCubicNormalizedGapSeventhDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventhDerivatives

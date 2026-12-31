import Trial.Power.OwnReference.MiddleCubicGapRatioFourthDerivatives

/-!
# Fifth-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
fifth derivative

`g'''''(r) = 5 * (128 r^9 - 1440 r^7 - 5112 r^6 - 8937 r^5 - 9963 r^4
  - 7362 r^3 - 3798 r^2 - 1269 r - 263) /
  (16 (1 + r)^6 (r^2 + r + 1)^4 sqrt (r^2 + r + 1))`.

The degree-nine numerator has rational sign certificates: it is negative on
`[0, 24/5]` and positive on `[29/6, ∞)`. Consequently `g''''` is strictly
decreasing on `[0, 24/5]` and strictly increasing on `[29/6, ∞)`, `g'''` is
concave there and convex on `[29/6, ∞)`, and the unique zero of `g''''` is
bracketed by `(387/100, 97/25)`.

We also record exact rational fifth-derivative values at the fresh rational
ratios `13/35` and `17/63` and at `0`, `3/5`, `5/3`, `1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives

/-- The explicit fifth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapFifthDeriv (r : ℝ) : ℝ :=
  5 * (128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 - 8937 * r ^ 5 -
      9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 - 1269 * r - 263) /
    (16 * (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 4 * Real.sqrt (r ^ 2 + r + 1))

private lemma fifth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_fifth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_fifth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_fifth_gapRadicand r).sqrt (fifth_gapRadicand_pos r).ne'

private lemma fifth_fourthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => -64 * x ^ 7 + 16 * x ^ 6 + 456 * x ^ 5 + 1235 * x ^ 4 +
        1540 * x ^ 3 + 1194 * x ^ 2 + 524 * x + 139)
      (-448 * r ^ 6 + 96 * r ^ 5 + 2280 * r ^ 4 + 4940 * r ^ 3 +
        4620 * r ^ 2 + 2388 * r + 524) r := by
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
  have h := (((((((h7.const_mul (-64)).add (h6.const_mul 16)).add
      (h5.const_mul 456)).add (h4.const_mul 1235)).add (h3.const_mul 1540)).add
      (h2.const_mul 1194)).add (h1.const_mul 524)).add_const 139
  convert h using 1
  ring

private lemma fifth_fourthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 8 * (1 + x) ^ 5 * (x ^ 2 + x + 1) ^ 3 *
        Real.sqrt (x ^ 2 + x + 1))
      (8 * ((5 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 3 +
          (1 + r) ^ 5 * (3 * (r ^ 2 + r + 1) ^ 2 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1) +
        (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow5 : HasDerivAt (fun x : ℝ => (1 + x) ^ 5) (5 * (1 + r) ^ 4) r := by
    convert hone.pow 5 using 1
    norm_num
  have hQ := hasDerivAt_fifth_gapRadicand r
  have hQ3 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 3)
      (3 * (r ^ 2 + r + 1) ^ 2 * (2 * r + 1)) r := by
    convert hQ.pow 3 using 1
  have hsqrt := hasDerivAt_fifth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 5 * (x ^ 2 + x + 1) ^ 3)
      (5 * (1 + r) ^ 4 * (r ^ 2 + r + 1) ^ 3 +
        (1 + r) ^ 5 * (3 * (r ^ 2 + r + 1) ^ 2 * (2 * r + 1))) r :=
    hpow5.mul hQ3
  have h := (hprod.const_mul 8).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit fourth-derivative function has the stated fifth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapFourthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapFourthDeriv
      (middleCubicNormalizedGapFifthDeriv r) r := by
  have hN := fifth_fourthNumerator_hasDerivAt r
  have hD := fifth_fourthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (fifth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      8 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapFourthDeriv middleCubicNormalizedGapFifthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (fifth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit fourth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapFourthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapFourthDeriv r =
      middleCubicNormalizedGapFifthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapFourthDeriv hr).deriv

/-- The genuine fifth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))))
      (middleCubicNormalizedGapFifthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapFourthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The fifth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))) r =
      middleCubicNormalizedGapFifthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private lemma fifth_fifthNumerator_neg_of_le_24_5 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 24 / 5) :
    128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 - 8937 * r ^ 5 -
      9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 - 1269 * r - 263 < 0 := by
  have hrep :
      128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 - 8937 * r ^ 5 -
        9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 - 1269 * r - 263 =
      -((1 / 2641807540224 : ℝ) *
        (513671875 * (24 / 5 - r) ^ 9 +
          16519921875 * r * (24 / 5 - r) ^ 8 +
          284577187500 * r ^ 2 * (24 / 5 - r) ^ 7 +
          3162822937500 * r ^ 3 * (24 / 5 - r) ^ 6 +
          24190848056250 * r ^ 4 * (24 / 5 - r) ^ 5 +
          126856657586250 * r ^ 5 * (24 / 5 - r) ^ 4 +
          441811175821500 * r ^ 6 * (24 / 5 - r) ^ 3 +
          929404745023500 * r ^ 7 * (24 / 5 - r) ^ 2 +
          936960786286875 * r ^ 8 * (24 / 5 - r) +
          5655790406203 * r ^ 9)) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (24 / 5 : ℝ) - r := by linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst r
    norm_num
  · have hpos' : 0 < (1 / 2641807540224 : ℝ) *
        (513671875 * (24 / 5 - r) ^ 9 +
          16519921875 * r * (24 / 5 - r) ^ 8 +
          284577187500 * r ^ 2 * (24 / 5 - r) ^ 7 +
          3162822937500 * r ^ 3 * (24 / 5 - r) ^ 6 +
          24190848056250 * r ^ 4 * (24 / 5 - r) ^ 5 +
          126856657586250 * r ^ 5 * (24 / 5 - r) ^ 4 +
          441811175821500 * r ^ 6 * (24 / 5 - r) ^ 3 +
          929404745023500 * r ^ 7 * (24 / 5 - r) ^ 2 +
          936960786286875 * r ^ 8 * (24 / 5 - r) +
          5655790406203 * r ^ 9) := by
      positivity
    linarith

private lemma fifth_fifthNumerator_pos_of_ge_29_6 {r : ℝ}
    (hr : 29 / 6 ≤ r) :
    0 < 128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 - 8937 * r ^ 5 -
      9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 - 1269 * r - 263 := by
  let s : ℝ := r - 29 / 6
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 - 8937 * r ^ 5 -
        9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 - 1269 * r - 263 =
      261508712509 / 629856 +
        1215949489763 / 11664 * s +
        146516914499 / 972 * s ^ 2 +
        46530302917 / 486 * s ^ 3 +
        1881014681 / 54 * s ^ 4 +
        71442847 / 9 * s ^ 5 +
        10441784 / 9 * s ^ 6 +
        106208 * s ^ 7 +
        5568 * s ^ 8 +
        128 * s ^ 9 := by
    dsimp [s]
    ring
  rw [hrep]
  positivity

private lemma fifth_fifthDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 16 * (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 4 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fifth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

/-- A rational fifth-order sign certificate: the fifth derivative is
strictly negative throughout `[0, 24/5]`. -/
theorem middleCubicNormalizedGapFifthDeriv_neg_of_le_24_5 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 24 / 5) :
    middleCubicNormalizedGapFifthDeriv r < 0 := by
  unfold middleCubicNormalizedGapFifthDeriv
  have hnum : 5 * (128 * r ^ 9 - 1440 * r ^ 7 - 5112 * r ^ 6 -
      8937 * r ^ 5 - 9963 * r ^ 4 - 7362 * r ^ 3 - 3798 * r ^ 2 -
      1269 * r - 263) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num)
      (fifth_fifthNumerator_neg_of_le_24_5 hr hrle)
  exact div_neg_of_neg_of_pos hnum (fifth_fifthDenominator_pos hr)

/-- A rational fifth-order sign certificate: the fifth derivative is
strictly positive throughout `[29/6, ∞)`. -/
theorem middleCubicNormalizedGapFifthDeriv_pos_of_ge_29_6 {r : ℝ}
    (hr : 29 / 6 ≤ r) :
    0 < middleCubicNormalizedGapFifthDeriv r := by
  unfold middleCubicNormalizedGapFifthDeriv
  exact div_pos
    (mul_pos (by norm_num) (fifth_fifthNumerator_pos_of_ge_29_6 hr))
    (fifth_fifthDenominator_pos (by linarith))

/-- The fourth derivative of the normalized gap is strictly decreasing on
`[0, 24/5]`. -/
theorem middleCubicNormalizedGapFourthDeriv_strictAntiOn_Icc_zero_24_5 :
    StrictAntiOn middleCubicNormalizedGapFourthDeriv (Icc 0 (24 / 5)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapFifthDeriv_neg_of_le_24_5 hx.1.le hx.2.le

/-- The fourth derivative of the normalized gap is strictly increasing on
`[29/6, ∞)`. -/
theorem middleCubicNormalizedGapFourthDeriv_strictMonoOn_Ici_29_6 :
    StrictMonoOn middleCubicNormalizedGapFourthDeriv (Ici (29 / 6)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifthDeriv) ?_ ?_ ?_
  · intro x hx
    change 29 / 6 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 6 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 6 < x at hx
    exact middleCubicNormalizedGapFifthDeriv_pos_of_ge_29_6 hx.le

/-- The third derivative of the normalized gap is concave on `[0, 24/5]`. -/
theorem middleCubicNormalizedGapThirdDeriv_concaveOn_Icc_zero_24_5 :
    ConcaveOn ℝ (Icc 0 (24 / 5)) middleCubicNormalizedGapThirdDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFourthDeriv)
    (f'' := middleCubicNormalizedGapFifthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapFifthDeriv_neg_of_le_24_5 hx.1.le hx.2.le).le

/-- The third derivative of the normalized gap is convex on `[29/6, ∞)`. -/
theorem middleCubicNormalizedGapThirdDeriv_convexOn_Ici_29_6 :
    ConvexOn ℝ (Ici (29 / 6)) middleCubicNormalizedGapThirdDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := middleCubicNormalizedGapFourthDeriv)
    (f'' := middleCubicNormalizedGapFifthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 29 / 6 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 6 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapThirdDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 6 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 6 < x at hx
    exact (middleCubicNormalizedGapFifthDeriv_pos_of_ge_29_6 hx.le).le

private lemma fifth_fourthNumerator_at_387_100 :
    0 < -64 * (387 / 100 : ℝ) ^ 7 + 16 * (387 / 100) ^ 6 +
      456 * (387 / 100) ^ 5 + 1235 * (387 / 100) ^ 4 +
      1540 * (387 / 100) ^ 3 + 1194 * (387 / 100) ^ 2 +
      524 * (387 / 100) + 139 := by
  norm_num

private lemma fifth_fourthNumerator_at_97_25 :
    -64 * (97 / 25 : ℝ) ^ 7 + 16 * (97 / 25) ^ 6 +
      456 * (97 / 25) ^ 5 + 1235 * (97 / 25) ^ 4 +
      1540 * (97 / 25) ^ 3 + 1194 * (97 / 25) ^ 2 +
      524 * (97 / 25) + 139 < 0 := by
  norm_num

private lemma fifth_fourthDenominator_pos {r : ℝ} (hr : 0 < r) :
    0 < 8 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 3 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := fifth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  positivity

/-- Exact unique zero bracket for the fourth derivative: `g''''` has exactly
one zero in `(387/100, 97/25)`. -/
theorem existsUnique_middleCubicNormalizedGapFourthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (387 / 100) (97 / 25) ∧
      middleCubicNormalizedGapFourthDeriv r = 0 := by
  have ha : (387 / 100 : ℝ) ≤ 97 / 25 := by norm_num
  have hcont : ContinuousOn middleCubicNormalizedGapFourthDeriv
      (Icc (387 / 100) (97 / 25)) := by
    intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hfa : 0 < middleCubicNormalizedGapFourthDeriv (387 / 100) := by
    unfold middleCubicNormalizedGapFourthDeriv
    exact div_pos fifth_fourthNumerator_at_387_100
      (fifth_fourthDenominator_pos (by norm_num))
  have hfb : middleCubicNormalizedGapFourthDeriv (97 / 25) < 0 := by
    unfold middleCubicNormalizedGapFourthDeriv
    exact div_neg_of_neg_of_pos fifth_fourthNumerator_at_97_25
      (fifth_fourthDenominator_pos (by norm_num))
  have hmem : (0 : ℝ) ∈ Ioo (middleCubicNormalizedGapFourthDeriv (97 / 25))
      (middleCubicNormalizedGapFourthDeriv (387 / 100)) := ⟨hfb, hfa⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo' ha hcont hmem
  refine ⟨x, ⟨hxmem, hxval⟩, ?_⟩
  intro y hy
  have hanti := middleCubicNormalizedGapFourthDeriv_strictAntiOn_Icc_zero_24_5
  have hxI : x ∈ Icc 0 (24 / 5) :=
    ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩
  have hyI : y ∈ Icc 0 (24 / 5) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hanti hyI hxI hlt
    rw [hy.2, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hanti hxI hyI hgt
    rw [hxval, hy.2] at h
    exact absurd h (lt_irrefl 0)

private lemma fifth_gapSqrt_three_fifths :
    Real.sqrt ((3 / 5 : ℝ) ^ 2 + 3 / 5 + 1) = 7 / 5 := by
  rw [show (3 / 5 : ℝ) ^ 2 + 3 / 5 + 1 = (7 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fifth_gapSqrt_five_thirds :
    Real.sqrt ((5 / 3 : ℝ) ^ 2 + 5 / 3 + 1) = 7 / 3 := by
  rw [show (5 / 3 : ℝ) ^ 2 + 5 / 3 + 1 = (7 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fifth_gapSqrt_thirteen_thirtyfifths :
    Real.sqrt ((13 / 35 : ℝ) ^ 2 + 13 / 35 + 1) = 43 / 35 := by
  rw [show (13 / 35 : ℝ) ^ 2 + 13 / 35 + 1 = (43 / 35) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma fifth_gapSqrt_seventeen_sixtythirds :
    Real.sqrt ((17 / 63 : ℝ) ^ 2 + 17 / 63 + 1) = 73 / 63 := by
  rw [show (17 / 63 : ℝ) ^ 2 + 17 / 63 + 1 = (73 / 63) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact fifth derivative at `0`. -/
theorem middleCubicNormalizedGapFifthDeriv_zero :
    middleCubicNormalizedGapFifthDeriv 0 = -1315 / 16 := by
  unfold middleCubicNormalizedGapFifthDeriv
  norm_num

/-- Exact fifth derivative at the rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapFifthDeriv_three_fifths :
    middleCubicNormalizedGapFifthDeriv (3 / 5) =
      -531804921875 / 94450499584 := by
  unfold middleCubicNormalizedGapFifthDeriv
  rw [fifth_gapSqrt_three_fifths]
  norm_num

/-- Exact fifth derivative at the rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapFifthDeriv_five_thirds :
    middleCubicNormalizedGapFifthDeriv (5 / 3) =
      -15498893565 / 94450499584 := by
  unfold middleCubicNormalizedGapFifthDeriv
  rw [fifth_gapSqrt_five_thirds]
  norm_num

/-- Exact fifth derivative at the fresh rational root ratio `13/35`. -/
theorem middleCubicNormalizedGapFifthDeriv_thirteen_thirtyfifths :
    middleCubicNormalizedGapFifthDeriv (13 / 35) =
      -5385518873586508429609375 / 384187775426975285379072 := by
  unfold middleCubicNormalizedGapFifthDeriv
  rw [fifth_gapSqrt_thirteen_thirtyfifths]
  norm_num

/-- Exact fifth derivative at the fresh rational root ratio `17/63`. -/
theorem middleCubicNormalizedGapFifthDeriv_seventeen_sixtythirds :
    middleCubicNormalizedGapFifthDeriv (17 / 63) =
      -4178576781932979891123288567 / 192910415325652297318400000 := by
  unfold middleCubicNormalizedGapFifthDeriv
  rw [fifth_gapSqrt_seventeen_sixtythirds]
  norm_num

/-- Exact fifth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapFifthDeriv_one :
    middleCubicNormalizedGapFifthDeriv 1 = -55 * Real.sqrt 3 / 72 := by
  unfold middleCubicNormalizedGapFifthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives

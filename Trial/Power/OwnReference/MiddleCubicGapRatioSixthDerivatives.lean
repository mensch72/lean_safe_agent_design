import Trial.Power.OwnReference.MiddleCubicGapRatioFifthDerivatives

/-!
# Sixth-order derivative statics of the normalized middle-cubic critical gap

For the normalized critical-point gap

`g(r) = (2 / 3) * sqrt (r^2 + r + 1) / (1 + r)`

of a monic cubic with adjacent root-gap ratio `r`, this file proves the explicit
sixth derivative

`g''''''(r) = 15 * (-512 r^11 - 128 r^10 + 8320 r^9 + 36720 r^8
  + 81780 r^7 + 117831 r^6 + 117810 r^5 + 85989 r^4 + 46608 r^3
  + 19169 r^2 + 5546 r + 995) /
  (32 (1 + r)^7 (r^2 + r + 1)^5 sqrt (r^2 + r + 1))`.

The degree-eleven numerator has rational sign certificates: it is positive on
`[0, 23/4]` and negative on `[29/5, ∞)`.  Consequently the fifth derivative is
strictly increasing on `[0, 23/4]` and strictly decreasing on `[29/5, ∞)`, the
fourth derivative is convex on `[0, 23/4]` and concave on `[29/5, ∞)`, and the
fifth derivative has a unique zero in `(24/5, 29/6)`.  We also record exact
sixth-derivative values at `0`, `1`, `3/5`, `5/3`, `7/8`, `8/7`, and the fresh
Eisenstein ratios `7/33` and `33/7`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixthDerivatives

open Set Filter
open scoped Topology
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioHigherDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFourthDerivatives
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioFifthDerivatives

/-- The explicit sixth derivative of `middleCubicNormalizedGapOfRatio`. -/
noncomputable def middleCubicNormalizedGapSixthDeriv (r : ℝ) : ℝ :=
  15 * (-512 * r ^ 11 - 128 * r ^ 10 + 8320 * r ^ 9 + 36720 * r ^ 8 +
      81780 * r ^ 7 + 117831 * r ^ 6 + 117810 * r ^ 5 + 85989 * r ^ 4 +
      46608 * r ^ 3 + 19169 * r ^ 2 + 5546 * r + 995) /
    (32 * (1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 5 * Real.sqrt (r ^ 2 + r + 1))

private lemma sixth_gapRadicand_pos (r : ℝ) : 0 < r ^ 2 + r + 1 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

private lemma hasDerivAt_sixth_gapRadicand (r : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * r + 1) r := by
  simpa [id, add_comm, add_left_comm, add_assoc, two_mul] using
    (((hasDerivAt_id r).pow 2).add (hasDerivAt_id r)).add_const 1

private lemma hasDerivAt_sixth_gapSqrt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + x + 1))
      ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))) r :=
  (hasDerivAt_sixth_gapRadicand r).sqrt (sixth_gapRadicand_pos r).ne'

private lemma sixth_fifthNumerator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 5 * (128 * x ^ 9 - 1440 * x ^ 7 - 5112 * x ^ 6 -
        8937 * x ^ 5 - 9963 * x ^ 4 - 7362 * x ^ 3 - 3798 * x ^ 2 -
        1269 * x - 263))
      (5 * (1152 * r ^ 8 - 10080 * r ^ 6 - 30672 * r ^ 5 - 44685 * r ^ 4 -
        39852 * r ^ 3 - 22086 * r ^ 2 - 7596 * r - 1269)) r := by
  have h9 : HasDerivAt (fun x : ℝ => x ^ 9) (9 * r ^ 8) r := by
    simpa using hasDerivAt_pow 9 r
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
  have h := ((((((((h9.const_mul 128).sub (h7.const_mul 1440)).sub
      (h6.const_mul 5112)).sub (h5.const_mul 8937)).sub (h4.const_mul 9963)).sub
      (h3.const_mul 7362)).sub (h2.const_mul 3798)).sub
      (h1.const_mul 1269)).sub_const 263
  have h5mul := h.const_mul 5
  convert h5mul using 1
  ring

private lemma sixth_fifthDenominator_hasDerivAt (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => 16 * (1 + x) ^ 6 * (x ^ 2 + x + 1) ^ 4 *
        Real.sqrt (x ^ 2 + x + 1))
      (16 * ((6 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 4 +
          (1 + r) ^ 6 * (4 * (r ^ 2 + r + 1) ^ 3 * (2 * r + 1))) *
            Real.sqrt (r ^ 2 + r + 1) +
        (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 4 *
          ((2 * r + 1) / (2 * Real.sqrt (r ^ 2 + r + 1))))) r := by
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add 1
  have hpow6 : HasDerivAt (fun x : ℝ => (1 + x) ^ 6) (6 * (1 + r) ^ 5) r := by
    convert hone.pow 6 using 1
    norm_num
  have hQ := hasDerivAt_sixth_gapRadicand r
  have hQ4 : HasDerivAt (fun x : ℝ => (x ^ 2 + x + 1) ^ 4)
      (4 * (r ^ 2 + r + 1) ^ 3 * (2 * r + 1)) r := by
    convert hQ.pow 4 using 1
  have hsqrt := hasDerivAt_sixth_gapSqrt r
  have hprod : HasDerivAt
      (fun x : ℝ => (1 + x) ^ 6 * (x ^ 2 + x + 1) ^ 4)
      (6 * (1 + r) ^ 5 * (r ^ 2 + r + 1) ^ 4 +
        (1 + r) ^ 6 * (4 * (r ^ 2 + r + 1) ^ 3 * (2 * r + 1))) r :=
    hpow6.mul hQ4
  have h := (hprod.const_mul 16).mul hsqrt
  convert h using 1
  · funext x
    simp only [Pi.mul_apply]
    ring
  · ring

/-- The explicit fifth-derivative function has the stated sixth derivative. -/
lemma hasDerivAt_middleCubicNormalizedGapFifthDeriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt middleCubicNormalizedGapFifthDeriv
      (middleCubicNormalizedGapSixthDeriv r) r := by
  have hN := sixth_fifthNumerator_hasDerivAt r
  have hD := sixth_fifthDenominator_hasDerivAt r
  have hs0 : Real.sqrt (r ^ 2 + r + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (sixth_gapRadicand_pos r)).ne'
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  have hD0 :
      16 * (1 + r) ^ 6 * (r ^ 2 + r + 1) ^ 4 *
        Real.sqrt (r ^ 2 + r + 1) ≠ 0 := by
    positivity
  have hquot := hN.div hD hD0
  unfold middleCubicNormalizedGapFifthDeriv middleCubicNormalizedGapSixthDeriv
  convert hquot using 1
  have hs2 : Real.sqrt (r ^ 2 + r + 1) ^ 2 = r ^ 2 + r + 1 :=
    Real.sq_sqrt (sixth_gapRadicand_pos r).le
  field_simp [hs0, h1r]
  ring_nf at hs2 ⊢
  rw [hs2]
  ring

/-- The explicit fifth-derivative function has the stated derivative. -/
theorem deriv_middleCubicNormalizedGapFifthDeriv {r : ℝ} (hr : 0 ≤ r) :
    deriv middleCubicNormalizedGapFifthDeriv r =
      middleCubicNormalizedGapSixthDeriv r :=
  (hasDerivAt_middleCubicNormalizedGapFifthDeriv hr).deriv

/-- The genuine sixth derivative of the normalized gap has the explicit
closed form on the positive root-ratio axis. -/
lemma hasDerivAt_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio)))))
      (middleCubicNormalizedGapSixthDeriv r) r := by
  apply (hasDerivAt_middleCubicNormalizedGapFifthDeriv hr.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hx

/-- The sixth derivative of the normalized gap equals the explicit
rational-square-root expression. -/
theorem deriv_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv (deriv (deriv middleCubicNormalizedGapOfRatio))))) r =
      middleCubicNormalizedGapSixthDeriv r :=
  (hasDerivAt_deriv_deriv_deriv_deriv_deriv_middleCubicNormalizedGapOfRatio hr).deriv

private lemma sixth_sixthNumerator_pos_of_le_23_4 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 23 / 4) :
    0 < -512 * r ^ 11 - 128 * r ^ 10 + 8320 * r ^ 9 + 36720 * r ^ 8 +
      81780 * r ^ 7 + 117831 * r ^ 6 + 117810 * r ^ 5 + 85989 * r ^ 4 +
      46608 * r ^ 3 + 19169 * r ^ 2 + 5546 * r + 995 := by
  have hrep :
      -512 * r ^ 11 - 128 * r ^ 10 + 8320 * r ^ 9 + 36720 * r ^ 8 +
        81780 * r ^ 7 + 117831 * r ^ 6 + 117810 * r ^ 5 + 85989 * r ^ 4 +
        46608 * r ^ 3 + 19169 * r ^ 2 + 5546 * r + 995 =
      (1 / 952809757913927 : ℝ) *
        (4173332480 * (23 / 4 - r) ^ 11 +
          179660914688 * r * (23 / 4 - r) ^ 10 +
          4225321140224 * r ^ 2 * (23 / 4 - r) ^ 9 +
          67795873431552 * r ^ 3 * (23 / 4 - r) ^ 8 +
          804689787568128 * r ^ 4 * (23 / 4 - r) ^ 7 +
          7159526090121216 * r ^ 5 * (23 / 4 - r) ^ 6 +
          47228049962032128 * r ^ 6 * (23 / 4 - r) ^ 5 +
          223944164768569344 * r ^ 7 * (23 / 4 - r) ^ 4 +
          726022131626959872 * r ^ 8 * (23 / 4 - r) ^ 3 +
          1454202914267941888 * r ^ 9 * (23 / 4 - r) ^ 2 +
          1406595887005163008 * r ^ 10 * (23 / 4 - r) +
          7441811163286528 * r ^ 11) := by
    ring
  rw [hrep]
  have hc : 0 ≤ (23 / 4 : ℝ) - r := by linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst r
    norm_num
  · positivity

private lemma sixth_sixthNumerator_neg_of_ge_29_5 {r : ℝ}
    (hr : 29 / 5 ≤ r) :
    -512 * r ^ 11 - 128 * r ^ 10 + 8320 * r ^ 9 + 36720 * r ^ 8 +
      81780 * r ^ 7 + 117831 * r ^ 6 + 117810 * r ^ 5 + 85989 * r ^ 4 +
      46608 * r ^ 3 + 19169 * r ^ 2 + 5546 * r + 995 < 0 := by
  let s : ℝ := r - 29 / 5
  have hs : 0 ≤ s := by
    dsimp [s]
    linarith
  have hrep :
      -512 * r ^ 11 - 128 * r ^ 10 + 8320 * r ^ 9 + 36720 * r ^ 8 +
        81780 * r ^ 7 + 117831 * r ^ 6 + 117810 * r ^ 5 + 85989 * r ^ 4 +
        46608 * r ^ 3 + 19169 * r ^ 2 + 5546 * r + 995 =
      -(1 / 48828125 : ℝ) *
        (58599856551521088 +
          3135212895350108160 * s +
          4772691228764646000 * s ^ 2 +
          3307437180250560000 * s ^ 3 +
          1363205394004087500 * s ^ 4 +
          369487335922950000 * s ^ 5 +
          68779590751265625 * s ^ 6 +
          8903271285937500 * s ^ 7 +
          791299031250000 * s ^ 8 +
          46211250000000 * s ^ 9 +
          1601250000000 * s ^ 10 +
          25000000000 * s ^ 11) := by
    dsimp [s]
    ring
  rw [hrep]
  have hpos : 0 < 58599856551521088 +
      3135212895350108160 * s +
      4772691228764646000 * s ^ 2 +
      3307437180250560000 * s ^ 3 +
      1363205394004087500 * s ^ 4 +
      369487335922950000 * s ^ 5 +
      68779590751265625 * s ^ 6 +
      8903271285937500 * s ^ 7 +
      791299031250000 * s ^ 8 +
      46211250000000 * s ^ 9 +
      1601250000000 * s ^ 10 +
      25000000000 * s ^ 11 := by
    positivity
  nlinarith

private lemma sixth_sixthDenominator_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 32 * (1 + r) ^ 7 * (r ^ 2 + r + 1) ^ 5 *
      Real.sqrt (r ^ 2 + r + 1) := by
  have hQ := sixth_gapRadicand_pos r
  have hs := Real.sqrt_pos.mpr hQ
  have h1 : 0 < (1 : ℝ) + r := by linarith
  positivity

/-- A rational sixth-order sign certificate: the sixth derivative is
strictly positive throughout `[0, 23/4]`. -/
theorem middleCubicNormalizedGapSixthDeriv_pos_of_le_23_4 {r : ℝ}
    (hr : 0 ≤ r) (hrle : r ≤ 23 / 4) :
    0 < middleCubicNormalizedGapSixthDeriv r := by
  unfold middleCubicNormalizedGapSixthDeriv
  exact div_pos
    (mul_pos (by norm_num) (sixth_sixthNumerator_pos_of_le_23_4 hr hrle))
    (sixth_sixthDenominator_pos hr)

/-- A rational sixth-order sign certificate: the sixth derivative is
strictly negative throughout `[29/5, ∞)`. -/
theorem middleCubicNormalizedGapSixthDeriv_neg_of_ge_29_5 {r : ℝ}
    (hr : 29 / 5 ≤ r) :
    middleCubicNormalizedGapSixthDeriv r < 0 := by
  unfold middleCubicNormalizedGapSixthDeriv
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num)
      (sixth_sixthNumerator_neg_of_ge_29_5 hr))
    (sixth_sixthDenominator_pos (by linarith))

/-- The fifth derivative of the normalized gap is strictly increasing on
`[0, 23/4]`. -/
theorem middleCubicNormalizedGapFifthDeriv_strictMonoOn_Icc_zero_23_4 :
    StrictMonoOn middleCubicNormalizedGapFifthDeriv (Icc 0 (23 / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := middleCubicNormalizedGapSixthDeriv) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact middleCubicNormalizedGapSixthDeriv_pos_of_le_23_4 hx.1.le hx.2.le

/-- The fifth derivative of the normalized gap is strictly decreasing on
`[29/5, ∞)`. -/
theorem middleCubicNormalizedGapFifthDeriv_strictAntiOn_Ici_29_5 :
    StrictAntiOn middleCubicNormalizedGapFifthDeriv (Ici (29 / 5)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (f' := middleCubicNormalizedGapSixthDeriv) ?_ ?_ ?_
  · intro x hx
    change 29 / 5 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 5 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 5 < x at hx
    exact middleCubicNormalizedGapSixthDeriv_neg_of_ge_29_5 hx.le

/-- The fourth derivative of the normalized gap is convex on `[0, 23/4]`. -/
theorem middleCubicNormalizedGapFourthDeriv_convexOn_Icc_zero_23_4 :
    ConvexOn ℝ (Icc 0 (23 / 4)) middleCubicNormalizedGapFourthDeriv := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := middleCubicNormalizedGapFifthDeriv)
    (f'' := middleCubicNormalizedGapSixthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv hx.1.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (middleCubicNormalizedGapSixthDeriv_pos_of_le_23_4 hx.1.le hx.2.le).le

/-- The fourth derivative of the normalized gap is concave on `[29/5, ∞)`. -/
theorem middleCubicNormalizedGapFourthDeriv_concaveOn_Ici_29_5 :
    ConcaveOn ℝ (Ici (29 / 5)) middleCubicNormalizedGapFourthDeriv := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (f' := middleCubicNormalizedGapFifthDeriv)
    (f'' := middleCubicNormalizedGapSixthDeriv) ?_ ?_ ?_ ?_
  · intro x hx
    change 29 / 5 ≤ x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 5 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFourthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 5 < x at hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 29 / 5 < x at hx
    exact (middleCubicNormalizedGapSixthDeriv_neg_of_ge_29_5 hx.le).le

/-- Exact unique zero bracket for the fifth derivative: `g'''''` has exactly
one zero in `(24/5, 29/6)`. -/
theorem existsUnique_middleCubicNormalizedGapFifthDeriv_eq_zero :
    ∃! r : ℝ, r ∈ Ioo (24 / 5) (29 / 6) ∧
      middleCubicNormalizedGapFifthDeriv r = 0 := by
  have ha : (24 / 5 : ℝ) ≤ 29 / 6 := by norm_num
  have hcont : ContinuousOn middleCubicNormalizedGapFifthDeriv
      (Icc (24 / 5) (29 / 6)) := by
    intro x hx
    exact (hasDerivAt_middleCubicNormalizedGapFifthDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hfa : middleCubicNormalizedGapFifthDeriv (24 / 5) < 0 :=
    middleCubicNormalizedGapFifthDeriv_neg_of_le_24_5 (by norm_num) le_rfl
  have hfb : 0 < middleCubicNormalizedGapFifthDeriv (29 / 6) :=
    middleCubicNormalizedGapFifthDeriv_pos_of_ge_29_6 le_rfl
  have hmem : (0 : ℝ) ∈ Ioo (middleCubicNormalizedGapFifthDeriv (24 / 5))
      (middleCubicNormalizedGapFifthDeriv (29 / 6)) := ⟨hfa, hfb⟩
  obtain ⟨x, hxmem, hxval⟩ := intermediate_value_Ioo ha hcont hmem
  refine ⟨x, ⟨hxmem, hxval⟩, ?_⟩
  intro y hy
  have hmono := middleCubicNormalizedGapFifthDeriv_strictMonoOn_Icc_zero_23_4
  have hxI : x ∈ Icc 0 (23 / 4) :=
    ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩
  have hyI : y ∈ Icc 0 (23 / 4) :=
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h := hmono hyI hxI hlt
    rw [hy.2, hxval] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := hmono hxI hyI hgt
    rw [hxval, hy.2] at h
    exact absurd h (lt_irrefl 0)

private lemma sixth_gapSqrt_three_fifths :
    Real.sqrt ((3 / 5 : ℝ) ^ 2 + 3 / 5 + 1) = 7 / 5 := by
  rw [show (3 / 5 : ℝ) ^ 2 + 3 / 5 + 1 = (7 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sixth_gapSqrt_five_thirds :
    Real.sqrt ((5 / 3 : ℝ) ^ 2 + 5 / 3 + 1) = 7 / 3 := by
  rw [show (5 / 3 : ℝ) ^ 2 + 5 / 3 + 1 = (7 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sixth_gapSqrt_seven_eighths :
    Real.sqrt ((7 / 8 : ℝ) ^ 2 + 7 / 8 + 1) = 13 / 8 := by
  rw [show (7 / 8 : ℝ) ^ 2 + 7 / 8 + 1 = (13 / 8) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sixth_gapSqrt_eight_sevenths :
    Real.sqrt ((8 / 7 : ℝ) ^ 2 + 8 / 7 + 1) = 13 / 7 := by
  rw [show (8 / 7 : ℝ) ^ 2 + 8 / 7 + 1 = (13 / 7) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sixth_gapSqrt_seven_thirtythirds :
    Real.sqrt ((7 / 33 : ℝ) ^ 2 + 7 / 33 + 1) = 37 / 33 := by
  rw [show (7 / 33 : ℝ) ^ 2 + 7 / 33 + 1 = (37 / 33) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sixth_gapSqrt_thirtythree_sevenths :
    Real.sqrt ((33 / 7 : ℝ) ^ 2 + 33 / 7 + 1) = 37 / 7 := by
  rw [show (33 / 7 : ℝ) ^ 2 + 33 / 7 + 1 = (37 / 7) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact sixth derivative at `0`. -/
theorem middleCubicNormalizedGapSixthDeriv_zero :
    middleCubicNormalizedGapSixthDeriv 0 = 14925 / 32 := by
  unfold middleCubicNormalizedGapSixthDeriv
  norm_num

/-- Exact sixth derivative at the rational root ratio `3/5`. -/
theorem middleCubicNormalizedGapSixthDeriv_three_fifths :
    middleCubicNormalizedGapSixthDeriv (3 / 5) =
      399782117578125 / 18512297918464 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_three_fifths]
  norm_num

/-- Exact sixth derivative at the rational root ratio `5/3`. -/
theorem middleCubicNormalizedGapSixthDeriv_five_thirds :
    middleCubicNormalizedGapSixthDeriv (5 / 3) =
      8718760192725 / 18512297918464 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_five_thirds]
  norm_num

/-- Exact sixth derivative at the rational root ratio `7/8`. -/
theorem middleCubicNormalizedGapSixthDeriv_seven_eighths :
    middleCubicNormalizedGapSixthDeriv (7 / 8) =
      147798368157295443968 / 20413826988327703125 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_seven_eighths]
  norm_num

/-- Exact sixth derivative at the rational root ratio `8/7`. -/
theorem middleCubicNormalizedGapSixthDeriv_eight_sevenths :
    middleCubicNormalizedGapSixthDeriv (8 / 7) =
      1760243109763229166691 / 653242463626486500000 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_eight_sevenths]
  norm_num

/-- Exact sixth derivative at the fresh Eisenstein root ratio `7/33`. -/
theorem middleCubicNormalizedGapSixthDeriv_seven_thirtythirds :
    middleCubicNormalizedGapSixthDeriv (7 / 33) =
      23449952491042373812854860247 / 182187644702167462912000000 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_seven_thirtythirds]
  norm_num

/-- Exact sixth derivative at the fresh Eisenstein root ratio `33/7`. -/
theorem middleCubicNormalizedGapSixthDeriv_thirtythree_sevenths :
    middleCubicNormalizedGapSixthDeriv (33 / 7) =
      50541003543726842428527 / 182187644702167462912000000 := by
  unfold middleCubicNormalizedGapSixthDeriv
  rw [sixth_gapSqrt_thirtythree_sevenths]
  norm_num

/-- Exact sixth derivative at the symmetric root ratio `1`. -/
theorem middleCubicNormalizedGapSixthDeriv_one :
    middleCubicNormalizedGapSixthDeriv 1 = 1505 * Real.sqrt 3 / 576 := by
  unfold middleCubicNormalizedGapSixthDeriv
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioSixthDerivatives

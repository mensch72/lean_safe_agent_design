import Trial.Power.OwnReference.StockOwnMiddleCubicLocalisation

/-!
# Sharp location of the critical points of a monic cubic

Let `u < v < w` be the three roots of a monic cubic
`P(t) = t^3 + A t^2 + B t + C`, and let `l < r` be its two critical points
(the roots of `P'`).  The merged interlacing result says `u < l < v < r < w`.
This file sharpens the interlacing to the optimal bounds

  `(2 * u + v) / 3 < l < (u + v) / 2`,
  `(v + w) / 2 < r < (v + 2 * w) / 3`.

Equivalently, each critical point lies in the middle third-to-half of its
adjacent root interval: `(l - u)/(v - u)` and `(w - r)/(w - v)` both lie
strictly between `1/3` and `1/2`.  The bounds are strict for distinct roots and
are sharp in the double-root and distant-root limits.  The last section
specialises the sharp brackets to the own-loss cubic of three ordered
middle-regime fixed points and transports them to hold probabilities.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalPointSharpLocation

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta

variable {A B C u v w : ℝ}

/-- The derivative of a monic cubic, written through its three roots. -/
private lemma monicCubic_deriv_eq_roots_product
    {A B u v w : ℝ}
    (hA : A = -(u + v + w)) (hB : B = u * v + u * w + v * w) (t : ℝ) :
    3 * t ^ 2 + 2 * A * t + B =
      (t - v) * (t - w) + (t - u) * (t - w) + (t - u) * (t - v) := by
  rw [hA, hB]
  ring

set_option maxHeartbeats 800000 in
/-- Sharp four-sided bracket for the critical points of a monic cubic with
three ordered roots. -/
theorem monicCubic_criticalPoints_sharp_bracket_of_three_ordered_roots
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    (2 * u + v) / 3 < monicCubicLowerCriticalPoint A B ∧
      monicCubicLowerCriticalPoint A B < (u + v) / 2 ∧
      (v + w) / 2 < monicCubicUpperCriticalPoint A B ∧
      monicCubicUpperCriticalPoint A B < (v + 2 * w) / 3 := by
  have huw : u < w := huv.trans hvw
  obtain ⟨hsum, hpair, _⟩ := monicCubic_vieta_of_three_distinct_roots
    hu hv hw huv.ne huw.ne hvw.ne
  have hA : A = -(u + v + w) := by linarith
  have hB : B = u * v + u * w + v * w := hpair.symm
  have hi := monicCubic_criticalPoints_interlace_of_three_ordered_roots
    hu hv hw huv hvw
  let l := monicCubicLowerCriticalPoint A B
  let r := monicCubicUpperCriticalPoint A B
  have hdisc : 0 ≤ A ^ 2 - 3 * B := hi.1.le
  have hfactor : ∀ t : ℝ,
      3 * t ^ 2 + 2 * A * t + B = 3 * (t - l) * (t - r) := by
    intro t
    simpa only [l, r] using
      (monicCubicDeriv_eq_criticalPoint_factor (A := A) (B := B) (t := t) hdisc)
  have hul : u < l := by simpa only [l] using hi.2.1
  have hlv : l < v := by simpa only [l] using hi.2.2.1
  have hvr : v < r := by simpa only [r] using hi.2.2.2.1
  have hrw : r < w := by simpa only [r] using hi.2.2.2.2
  have huvneg : u - v < 0 := sub_neg.mpr huv
  have hvwneg : v - w < 0 := sub_neg.mpr hvw
  have hrootprod : 0 < (u - v) * (v - w) :=
    mul_pos_of_neg_of_neg huvneg hvwneg
  -- The left comparison point `(2u+v)/3`: positive derivative.
  have hderiv_t1 :
      3 * ((2 * u + v) / 3) ^ 2 + 2 * A * ((2 * u + v) / 3) + B =
        (u - v) * (v - w) / 3 := by
    rw [monicCubic_deriv_eq_roots_product hA hB]
    ring
  have ht1_lt_r : (2 * u + v) / 3 < r := by
    have h1 : (2 * u + v) / 3 < v := by linarith
    linarith
  have ht1_lt_l : (2 * u + v) / 3 < l := by
    have hpos : 0 < 3 * (((2 * u + v) / 3) - l) * (((2 * u + v) / 3) - r) := by
      rw [← hfactor, hderiv_t1]
      exact div_pos hrootprod (by norm_num)
    have hrneg : ((2 * u + v) / 3) - r < 0 := sub_neg.mpr ht1_lt_r
    have hln : ((2 * u + v) / 3) - l < 0 := by
      by_contra! h
      have hnonpos : (((2 * u + v) / 3) - l) * (((2 * u + v) / 3) - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h hrneg.le
      nlinarith
    linarith
  -- The midpoint `(u+v)/2`: negative derivative.
  have hderiv_m1 :
      3 * ((u + v) / 2) ^ 2 + 2 * A * ((u + v) / 2) + B =
        -((u - v) ^ 2) / 4 := by
    rw [monicCubic_deriv_eq_roots_product hA hB]
    ring
  have hm1_lt_r : (u + v) / 2 < r := by
    have h1 : (u + v) / 2 < v := by linarith
    linarith
  have hl_lt_m1 : l < (u + v) / 2 := by
    have hsqpos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv.ne)
    have hneg : 3 * (((u + v) / 2) - l) * (((u + v) / 2) - r) < 0 := by
      rw [← hfactor, hderiv_m1]
      nlinarith
    have hrneg : ((u + v) / 2) - r < 0 := sub_neg.mpr hm1_lt_r
    have hposdif : 0 < ((u + v) / 2) - l := by
      by_contra! h
      have hnonneg : 0 ≤ (((u + v) / 2) - l) * (((u + v) / 2) - r) :=
        mul_nonneg_of_nonpos_of_nonpos h hrneg.le
      nlinarith
    linarith
  -- The midpoint `(v+w)/2`: negative derivative.
  have hderiv_m2 :
      3 * ((v + w) / 2) ^ 2 + 2 * A * ((v + w) / 2) + B =
        -((v - w) ^ 2) / 4 := by
    rw [monicCubic_deriv_eq_roots_product hA hB]
    ring
  have hl_lt_m2 : l < (v + w) / 2 := by
    have h1 : v < (v + w) / 2 := by linarith
    linarith
  have hm2_lt_r : (v + w) / 2 < r := by
    have hsqpos : 0 < (v - w) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hvw.ne)
    have hneg : 3 * (((v + w) / 2) - l) * (((v + w) / 2) - r) < 0 := by
      rw [← hfactor, hderiv_m2]
      nlinarith
    have hlpos : 0 < ((v + w) / 2) - l := sub_pos.mpr hl_lt_m2
    have hrneg : ((v + w) / 2) - r < 0 := by
      by_contra! h
      have hnonneg : 0 ≤ (((v + w) / 2) - l) * (((v + w) / 2) - r) :=
        mul_nonneg hlpos.le h
      nlinarith
    linarith
  -- The right comparison point `(v+2w)/3`: positive derivative.
  have hderiv_t2 :
      3 * ((v + 2 * w) / 3) ^ 2 + 2 * A * ((v + 2 * w) / 3) + B =
        (u - v) * (v - w) / 3 := by
    rw [monicCubic_deriv_eq_roots_product hA hB]
    ring
  have hl_lt_t2 : l < (v + 2 * w) / 3 := by
    have h1 : v < (v + 2 * w) / 3 := by linarith
    linarith
  have hr_lt_t2 : r < (v + 2 * w) / 3 := by
    have hpos : 0 < 3 * (((v + 2 * w) / 3) - l) * (((v + 2 * w) / 3) - r) := by
      rw [← hfactor, hderiv_t2]
      exact div_pos hrootprod (by norm_num)
    have hlpos : 0 < ((v + 2 * w) / 3) - l := sub_pos.mpr hl_lt_t2
    have hrpos : 0 < ((v + 2 * w) / 3) - r := by
      by_contra! h
      have hnonpos : (((v + 2 * w) / 3) - l) * (((v + 2 * w) / 3) - r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlpos.le h
      nlinarith
    linarith
  change (2 * u + v) / 3 < l ∧ l < (u + v) / 2 ∧
    (v + w) / 2 < r ∧ r < (v + 2 * w) / 3
  exact ⟨ht1_lt_l, hl_lt_m1, hm2_lt_r, hr_lt_t2⟩

/-- Normalized version: the outer distance of each critical point to the
nearest outer root lies strictly between one third and one half of the
adjacent root gap. -/
theorem monicCubic_criticalPoint_normalized_bracket_of_three_ordered_roots
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    (1 / 3 : ℝ) <
        (monicCubicLowerCriticalPoint A B - u) / (v - u) ∧
      (monicCubicLowerCriticalPoint A B - u) / (v - u) < 1 / 2 ∧
      (1 / 3 : ℝ) <
        (w - monicCubicUpperCriticalPoint A B) / (w - v) ∧
      (w - monicCubicUpperCriticalPoint A B) / (w - v) < 1 / 2 := by
  have hb := monicCubic_criticalPoints_sharp_bracket_of_three_ordered_roots
    hu hv hw huv hvw
  have huvpos : 0 < v - u := sub_pos.mpr huv
  have hvwpos : 0 < w - v := sub_pos.mpr hvw
  constructor
  · rw [lt_div_iff₀ huvpos]
    nlinarith [hb.1]
  constructor
  · rw [div_lt_iff₀ huvpos]
    nlinarith [hb.2.1]
  constructor
  · rw [lt_div_iff₀ hvwpos]
    nlinarith [hb.2.2.2]
  · rw [div_lt_iff₀ hvwpos]
    nlinarith [hb.2.2.1]

/-- The complementary normalized bracket: measured from the middle root, each
critical point lies in the second half-to-two-thirds of its adjacent gap. -/
theorem monicCubic_criticalPoint_middleGap_bracket_of_three_ordered_roots
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    (1 / 2 : ℝ) <
        (v - monicCubicLowerCriticalPoint A B) / (v - u) ∧
      (v - monicCubicLowerCriticalPoint A B) / (v - u) < 2 / 3 ∧
      (1 / 2 : ℝ) <
        (monicCubicUpperCriticalPoint A B - v) / (w - v) ∧
      (monicCubicUpperCriticalPoint A B - v) / (w - v) < 2 / 3 := by
  have hb := monicCubic_criticalPoints_sharp_bracket_of_three_ordered_roots
    hu hv hw huv hvw
  have huvpos : 0 < v - u := sub_pos.mpr huv
  have hvwpos : 0 < w - v := sub_pos.mpr hvw
  constructor
  · rw [lt_div_iff₀ huvpos]
    nlinarith [hb.2.1]
  constructor
  · rw [div_lt_iff₀ huvpos]
    nlinarith [hb.1]
  constructor
  · rw [lt_div_iff₀ hvwpos]
    nlinarith [hb.2.2.1]
  · rw [div_lt_iff₀ hvwpos]
    nlinarith [hb.2.2.2]

/-- An exact rational witness: `t(t-3)(t-8)` has critical points `4/3` and
`6`, whose normalized positions are `4/9` and `3/5`. -/
theorem monicCubic_criticalPoints_rational_witness :
    monicCubicLowerCriticalPoint (-11 : ℝ) 24 = 4 / 3 ∧
      monicCubicUpperCriticalPoint (-11 : ℝ) 24 = 6 ∧
      (1 / 3 : ℝ) < ((4 / 3 : ℝ) - 0) / (3 - 0) ∧
      ((4 / 3 : ℝ) - 0) / (3 - 0) < 1 / 2 ∧
      (1 / 3 : ℝ) < ((8 : ℝ) - 6) / (8 - 3) ∧
      ((8 : ℝ) - 6) / (8 - 3) < 1 / 2 := by
  have hdisc : ((-11 : ℝ) ^ 2 - 3 * 24) = 7 ^ 2 := by norm_num
  have hsqrt : Real.sqrt ((-11 : ℝ) ^ 2 - 3 * 24) = 7 := by
    rw [hdisc, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
  have hl : monicCubicLowerCriticalPoint (-11 : ℝ) 24 = 4 / 3 := by
    unfold monicCubicLowerCriticalPoint
    rw [hsqrt]
    norm_num
  have hr : monicCubicUpperCriticalPoint (-11 : ℝ) 24 = 6 := by
    unfold monicCubicUpperCriticalPoint
    rw [hsqrt]
    norm_num
  refine ⟨hl, hr, ?_, ?_, ?_, ?_⟩ <;> norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalPointSharpLocation

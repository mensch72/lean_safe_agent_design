import Trial.Power.OwnReference.MiddleCubicGapRatioRefinements
import Trial.Power.OwnReference.MiddleCubicNearUpperFamilyCertificates

/-!
# Monotonicity, invariance and threshold laws for the middle-cubic gap ratio

Let `u < v < w` be the three ordered roots of a monic cubic
`P(t) = t^3 + A t^2 + B t + C`, and let
`a = v - u`, `b = w - v`, `r = b / a` be the root gap ratio.

This file extends `MiddleCubicGapRatioRefinements` and
`MiddleCubicNearUpperFamilyCertificates` with:

* the exact normalized critical-point gap as a function of `r`,
  `(2/3) sqrt (r^2 + r + 1) / (1 + r)`, and the identity
  `g(r)^2 = 1/3 + (r - 1)^2 / (9 (1 + r)^2)`;
* the inversion symmetry `g(1/r) = g(r)`, the exact equality locus
  `g(r1) = g(r2) ↔ r1 = r2 ∨ r1 r2 = 1`, strict monotonicity on `(0, 1]`
  and `[1, ∞)`, and the sharp range `sqrt 3 / 3 ≤ g(r) < 2/3`;
* threshold characterisations of the type `g(r) ≥ c` in terms of a
  quadratic inequality in `r` and in terms of `r + r⁻¹`, in particular
  `g(r) ≥ 3/5 ↔ 19 r^2 - 62 r + 19 ≥ 0` and
  `g(r) ≥ 26/45 ↔ r ≤ 7/8 ∨ 8/7 ≤ r`;
* strict monotonicity of the normalized lower critical position in `r`
  and fresh rational threshold characterisations such as
  `q < 3/7 ↔ r < 8/7`, `q < 4/9 ↔ r < 5/3`, `q < 2/5 ↔ r < 3/5`;
* a fresh exact rational witness with roots `0, 7, 15`, and the
  threshold position of the near-upper family `0, 4n, 3n^2 + 2n - 1`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioMonotonicity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalGapBounds
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalPointSharpLocation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioRefinements
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperFamilyCertificates

variable {A B C u v w : ℝ}

/-! ### Pure functions of the gap ratio -/

/-- The normalized lower critical position as a function of the root gap ratio. -/
noncomputable def middleCubicLowerCriticalPositionOfRatio (r : ℝ) : ℝ :=
  (2 + r - Real.sqrt (r ^ 2 + r + 1)) / 3

/-- The normalized critical-point gap as a function of the root gap ratio. -/
noncomputable def middleCubicNormalizedGapOfRatio (r : ℝ) : ℝ :=
  (2 / 3) * Real.sqrt (r ^ 2 + r + 1) / (1 + r)

/-- The gap ratio recovered from a normalized lower critical position. -/
noncomputable def middleCubicGapRatioOfPosition (q : ℝ) : ℝ :=
  (3 * q - 1) * (1 - q) / (1 - 2 * q)

/-! ### Elementary bounds and algebraic identities for the normalized gap -/

theorem middleCubicNormalizedGapOfRatio_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ middleCubicNormalizedGapOfRatio r := by
  unfold middleCubicNormalizedGapOfRatio
  exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)

theorem middleCubicNormalizedGapOfRatio_pos {r : ℝ} (hr : 0 < r) :
    0 < middleCubicNormalizedGapOfRatio r := by
  unfold middleCubicNormalizedGapOfRatio
  have hX : 0 < r ^ 2 + r + 1 := by nlinarith [sq_nonneg r]
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hX)) (by linarith)

theorem middleCubicNormalizedGapOfRatio_sq {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapOfRatio r ^ 2 =
      (4 / 9) * (r ^ 2 + r + 1) / (1 + r) ^ 2 := by
  unfold middleCubicNormalizedGapOfRatio
  have hX : 0 ≤ r ^ 2 + r + 1 := by nlinarith [sq_nonneg (r + 1 / 2)]
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith
  rw [div_pow, mul_pow, Real.sq_sqrt hX]
  norm_num

theorem middleCubicNormalizedGapOfRatio_sq_eq_one_third_add {r : ℝ} (hr : 0 ≤ r) :
    middleCubicNormalizedGapOfRatio r ^ 2 =
      1 / 3 + (r - 1) ^ 2 / (9 * (1 + r) ^ 2) := by
  rw [middleCubicNormalizedGapOfRatio_sq hr]
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith
  field_simp [h1]
  ring

theorem middleCubicNormalizedGapOfRatio_sq_sub_sq {r1 r2 : ℝ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    middleCubicNormalizedGapOfRatio r2 ^ 2 - middleCubicNormalizedGapOfRatio r1 ^ 2 =
      (4 / 9) * ((r1 - r2) * (1 - r1 * r2)) /
        ((1 + r1) ^ 2 * (1 + r2) ^ 2) := by
  rw [middleCubicNormalizedGapOfRatio_sq hr1, middleCubicNormalizedGapOfRatio_sq hr2]
  have h1 : (1 : ℝ) + r1 ≠ 0 := by linarith
  have h2 : (1 : ℝ) + r2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem middleCubicNormalizedGapOfRatio_inv {r : ℝ} (hr : 0 < r) :
    middleCubicNormalizedGapOfRatio (1 / r) = middleCubicNormalizedGapOfRatio r := by
  have hsq : middleCubicNormalizedGapOfRatio (1 / r) ^ 2 =
      middleCubicNormalizedGapOfRatio r ^ 2 := by
    rw [middleCubicNormalizedGapOfRatio_sq (by positivity),
        middleCubicNormalizedGapOfRatio_sq hr.le]
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr.ne'
    field_simp [h1, hr0]
    ring
  have hnonneg1 : 0 ≤ middleCubicNormalizedGapOfRatio (1 / r) :=
    middleCubicNormalizedGapOfRatio_nonneg (by positivity)
  have hnonneg2 : 0 ≤ middleCubicNormalizedGapOfRatio r :=
    middleCubicNormalizedGapOfRatio_nonneg hr.le
  exact (sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq

/-! ### Monotonicity and equality locus of the normalized gap -/

theorem middleCubicNormalizedGapOfRatio_gt_of_lt_of_mul_lt_one
    {r1 r2 : ℝ} (hr1 : 0 < r1) (hlt : r1 < r2) (hprod : r1 * r2 < 1) :
    middleCubicNormalizedGapOfRatio r2 < middleCubicNormalizedGapOfRatio r1 := by
  have hr2 : 0 < r2 := hr1.trans hlt
  have hdiff : middleCubicNormalizedGapOfRatio r2 ^ 2 -
      middleCubicNormalizedGapOfRatio r1 ^ 2 < 0 := by
    rw [middleCubicNormalizedGapOfRatio_sq_sub_sq hr1.le hr2.le]
    have hnum : (r1 - r2) * (1 - r1 * r2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hden : 0 < (1 + r1) ^ 2 * (1 + r2) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hnum) hden
  have hs : middleCubicNormalizedGapOfRatio r2 ^ 2 <
      middleCubicNormalizedGapOfRatio r1 ^ 2 := by linarith
  exact (sq_lt_sq₀ (middleCubicNormalizedGapOfRatio_pos hr2).le
    (middleCubicNormalizedGapOfRatio_pos hr1).le).mp hs

theorem middleCubicNormalizedGapOfRatio_lt_of_lt_of_one_lt_mul
    {r1 r2 : ℝ} (hr1 : 0 < r1) (hlt : r1 < r2) (hprod : 1 < r1 * r2) :
    middleCubicNormalizedGapOfRatio r1 < middleCubicNormalizedGapOfRatio r2 := by
  have hr2 : 0 < r2 := hr1.trans hlt
  have hdiff : 0 < middleCubicNormalizedGapOfRatio r2 ^ 2 -
      middleCubicNormalizedGapOfRatio r1 ^ 2 := by
    rw [middleCubicNormalizedGapOfRatio_sq_sub_sq hr1.le hr2.le]
    have hnum : 0 < (r1 - r2) * (1 - r1 * r2) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hden : 0 < (1 + r1) ^ 2 * (1 + r2) ^ 2 := by positivity
    exact div_pos (mul_pos (by norm_num) hnum) hden
  have hs : middleCubicNormalizedGapOfRatio r1 ^ 2 <
      middleCubicNormalizedGapOfRatio r2 ^ 2 := by linarith
  exact (sq_lt_sq₀ (middleCubicNormalizedGapOfRatio_pos hr1).le
    (middleCubicNormalizedGapOfRatio_pos hr2).le).mp hs

theorem middleCubicNormalizedGapOfRatio_eq_iff {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) :
    middleCubicNormalizedGapOfRatio r1 = middleCubicNormalizedGapOfRatio r2 ↔
      r1 = r2 ∨ r1 * r2 = 1 := by
  constructor
  · intro heq
    have hsq : middleCubicNormalizedGapOfRatio r1 ^ 2 =
        middleCubicNormalizedGapOfRatio r2 ^ 2 := by rw [heq]
    have hdiff := middleCubicNormalizedGapOfRatio_sq_sub_sq hr1.le hr2.le
    have hzero : (4 / 9 : ℝ) * ((r1 - r2) * (1 - r1 * r2)) /
        ((1 + r1) ^ 2 * (1 + r2) ^ 2) = 0 := by linarith
    have hden : (1 + r1) ^ 2 * (1 + r2) ^ 2 ≠ 0 := by positivity
    have hfactor : (4 / 9 : ℝ) * ((r1 - r2) * (1 - r1 * r2)) = 0 := by
      exact (div_eq_zero_iff.mp hzero).resolve_right hden
    have hprodzero : (r1 - r2) * (1 - r1 * r2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprodzero with h | h
    · left; linarith
    · right; linarith
  · intro h
    rcases h with h | h
    · rw [h]
    · have h2 : r2 = 1 / r1 := by
        field_simp [hr1.ne']
        linarith
      rw [h2, middleCubicNormalizedGapOfRatio_inv hr1]

theorem middleCubicNormalizedGapOfRatio_antitoneOn_Ioc :
    AntitoneOn middleCubicNormalizedGapOfRatio (Set.Ioc 0 1) := by
  intro r1 hr1 r2 hr2 hle
  rcases hle.lt_or_eq with hlt | heq
  · have hr1pos : 0 < r1 := hr1.1
    have hr2pos : 0 < r2 := hr2.1
    have hlt1 : r1 < 1 := lt_of_lt_of_le hlt hr2.2
    have hprod : r1 * r2 < 1 := by
      calc r1 * r2 < 1 * r2 := mul_lt_mul_of_pos_right hlt1 hr2pos
        _ = r2 := one_mul _
        _ ≤ 1 := hr2.2
    exact (middleCubicNormalizedGapOfRatio_gt_of_lt_of_mul_lt_one
      hr1pos hlt hprod).le
  · rw [heq]

theorem middleCubicNormalizedGapOfRatio_monotoneOn_Ici :
    MonotoneOn middleCubicNormalizedGapOfRatio (Set.Ici 1) := by
  intro r1 hr1 r2 hr2 hle
  rcases hle.lt_or_eq with hlt | heq
  · have h1le : 1 ≤ r1 := hr1
    have hr2gt : 1 < r2 := lt_of_le_of_lt h1le hlt
    have hprod : 1 < r1 * r2 := by
      calc 1 < r2 := hr2gt
        _ = 1 * r2 := (one_mul _).symm
        _ ≤ r1 * r2 := mul_le_mul_of_nonneg_right h1le (by linarith : 0 ≤ r2)
    exact (middleCubicNormalizedGapOfRatio_lt_of_lt_of_one_lt_mul
      (by linarith) hlt hprod).le
  · rw [heq]

/-! ### Sharp range and equality at the equally spaced roots -/

theorem middleCubicNormalizedGapOfRatio_ge_sqrt_three_div_three {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt 3 / 3 ≤ middleCubicNormalizedGapOfRatio r := by
  have hsq : (Real.sqrt 3 / 3 : ℝ) ^ 2 ≤ middleCubicNormalizedGapOfRatio r ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h := middleCubicNormalizedGapOfRatio_sq_eq_one_third_add hr
    rw [h]
    have hnonneg : 0 ≤ (r - 1) ^ 2 / (9 * (1 + r) ^ 2) := by positivity
    norm_num
    linarith
  exact (sq_le_sq₀ (by positivity) (middleCubicNormalizedGapOfRatio_nonneg hr)).mp hsq

theorem middleCubicNormalizedGapOfRatio_sq_eq_one_third_iff {r : ℝ} (hr : 0 < r) :
    middleCubicNormalizedGapOfRatio r ^ 2 = 1 / 3 ↔ r = 1 := by
  rw [middleCubicNormalizedGapOfRatio_sq_eq_one_third_add hr.le]
  constructor
  · intro h
    have hterm : (r - 1) ^ 2 / (9 * (1 + r) ^ 2) = 0 := by linarith
    have hden : 0 < 9 * (1 + r) ^ 2 := by positivity
    have hnum : (r - 1) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp hterm).resolve_right hden.ne'
    nlinarith
  · intro h
    rw [h]
    norm_num

theorem middleCubicNormalizedGapOfRatio_lt_two_thirds {r : ℝ} (hr : 0 < r) :
    middleCubicNormalizedGapOfRatio r < 2 / 3 := by
  have hsq : middleCubicNormalizedGapOfRatio r ^ 2 < (2 / 3 : ℝ) ^ 2 := by
    rw [middleCubicNormalizedGapOfRatio_sq hr.le]
    have hden : 0 < (1 + r) ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    have : 4 / 9 * (r ^ 2 + r + 1) < 4 / 9 * (1 + r) ^ 2 := by
      have hpos : 0 < r := hr
      nlinarith [mul_pos hr hr]
    nlinarith [this, sq_nonneg (1 + r)]
  exact (sq_lt_sq₀ (middleCubicNormalizedGapOfRatio_pos hr).le
    (by norm_num : (0 : ℝ) ≤ 2 / 3)).mp hsq

/-! ### Threshold characterisations for the normalized gap -/

theorem middleCubicNormalizedGapOfRatio_ge_iff_sq {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) :
    c ≤ middleCubicNormalizedGapOfRatio r ↔
      c ^ 2 ≤ (4 / 9) * (r ^ 2 + r + 1) / (1 + r) ^ 2 := by
  have hg : 0 ≤ middleCubicNormalizedGapOfRatio r :=
    (middleCubicNormalizedGapOfRatio_pos hr).le
  constructor
  · intro h
    rw [← middleCubicNormalizedGapOfRatio_sq hr.le]
    simpa [sq] using mul_self_le_mul_self hc h
  · intro h
    rw [← middleCubicNormalizedGapOfRatio_sq hr.le] at h
    exact (sq_le_sq₀ hc hg).mp h

theorem middleCubicNormalizedGapOfRatio_ge_three_fifths_iff {r : ℝ} (hr : 0 < r) :
    3 / 5 ≤ middleCubicNormalizedGapOfRatio r ↔
      0 ≤ 19 * r ^ 2 - 62 * r + 19 := by
  rw [middleCubicNormalizedGapOfRatio_ge_iff_sq hr (by norm_num)]
  have hden : 0 < (1 + r) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hdiff : (4 / 9 : ℝ) * (r ^ 2 + r + 1) -
      (3 / 5 : ℝ) ^ 2 * (1 + r) ^ 2 =
        (1 / 225 : ℝ) * (19 * r ^ 2 - 62 * r + 19) := by ring
  constructor <;> intro h <;> nlinarith [hdiff, h]

theorem middleCubicNormalizedGapOfRatio_ge_three_fifths_iff_reciprocal
    {r : ℝ} (hr : 0 < r) :
    3 / 5 ≤ middleCubicNormalizedGapOfRatio r ↔ 62 / 19 ≤ r + r⁻¹ := by
  rw [middleCubicNormalizedGapOfRatio_ge_three_fifths_iff hr]
  have hr0 : r ≠ 0 := hr.ne'
  have hident : r * (19 * (r + r⁻¹) - 62) = 19 * r ^ 2 - 62 * r + 19 := by
    field_simp [hr0]
    ring
  constructor
  · intro h
    have hnonneg : 0 ≤ r * (19 * (r + r⁻¹) - 62) := by linarith
    have hnonneg2 : 0 ≤ 19 * (r + r⁻¹) - 62 :=
      nonneg_of_mul_nonneg_right hnonneg hr
    linarith
  · intro h
    rw [← hident]
    exact mul_nonneg hr.le (by linarith)

theorem middleCubicNormalizedGapOfRatio_ge_26_45_iff {r : ℝ} (hr : 0 < r) :
    26 / 45 ≤ middleCubicNormalizedGapOfRatio r ↔
      r ≤ 7 / 8 ∨ 8 / 7 ≤ r := by
  have hpoly : 26 / 45 ≤ middleCubicNormalizedGapOfRatio r ↔
      0 ≤ (8 * r - 7) * (7 * r - 8) := by
    rw [middleCubicNormalizedGapOfRatio_ge_iff_sq hr (by norm_num)]
    have hden : 0 < (1 + r) ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hdiff : (4 / 9 : ℝ) * (r ^ 2 + r + 1) -
        (26 / 45 : ℝ) ^ 2 * (1 + r) ^ 2 =
          (4 / 2025 : ℝ) * (56 * r ^ 2 - 113 * r + 56) := by ring
    have hfac : (8 * r - 7) * (7 * r - 8) = 56 * r ^ 2 - 113 * r + 56 := by ring
    constructor <;> intro h <;> nlinarith [hdiff, h, hfac]
  rw [hpoly]
  constructor
  · intro hp
    by_cases h : r ≤ 7 / 8
    · exact Or.inl h
    · right
      push_neg at h
      by_contra hlt
      push_neg at hlt
      have h1 : 0 < 8 * r - 7 := by linarith
      have h2 : 7 * r - 8 < 0 := by linarith
      have hneg : (8 * r - 7) * (7 * r - 8) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      linarith
  · intro hdisj
    rcases hdisj with h | h
    · have h1 : 8 * r - 7 ≤ 0 := by linarith
      have h2 : 7 * r - 8 ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ 8 * r - 7 := by linarith
      have h2 : 0 ≤ 7 * r - 8 := by linarith
      exact mul_nonneg h1 h2

theorem middleCubicNormalizedGapOfRatio_seven_eighths :
    middleCubicNormalizedGapOfRatio (7 / 8) = 26 / 45 := by
  unfold middleCubicNormalizedGapOfRatio
  have hsqrt : Real.sqrt ((7 / 8 : ℝ) ^ 2 + 7 / 8 + 1) = 13 / 8 := by
    rw [show (7 / 8 : ℝ) ^ 2 + 7 / 8 + 1 = (13 / 8) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsqrt]
  norm_num

theorem middleCubicNormalizedGapOfRatio_eight_sevenths :
    middleCubicNormalizedGapOfRatio (8 / 7) = 26 / 45 := by
  rw [show (8 / 7 : ℝ) = 1 / (7 / 8) by norm_num]
  rw [middleCubicNormalizedGapOfRatio_inv (by norm_num : (0 : ℝ) < 7 / 8)]
  exact middleCubicNormalizedGapOfRatio_seven_eighths

theorem middleCubicNormalizedGapOfRatio_gt_iff_sq {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) :
    c < middleCubicNormalizedGapOfRatio r ↔
      c ^ 2 < (4 / 9) * (r ^ 2 + r + 1) / (1 + r) ^ 2 := by
  have hg : 0 ≤ middleCubicNormalizedGapOfRatio r :=
    (middleCubicNormalizedGapOfRatio_pos hr).le
  constructor
  · intro h
    rw [← middleCubicNormalizedGapOfRatio_sq hr.le]
    exact (sq_lt_sq₀ hc hg).mpr h
  · intro h
    rw [← middleCubicNormalizedGapOfRatio_sq hr.le] at h
    exact (sq_lt_sq₀ hc hg).mp h

theorem middleCubicNormalizedGapOfRatio_gt_26_45_iff {r : ℝ} (hr : 0 < r) :
    26 / 45 < middleCubicNormalizedGapOfRatio r ↔
      r < 7 / 8 ∨ 8 / 7 < r := by
  have hpoly : 26 / 45 < middleCubicNormalizedGapOfRatio r ↔
      0 < (8 * r - 7) * (7 * r - 8) := by
    rw [middleCubicNormalizedGapOfRatio_gt_iff_sq hr (by norm_num)]
    have hden : 0 < (1 + r) ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    have hdiff : (4 / 9 : ℝ) * (r ^ 2 + r + 1) -
        (26 / 45 : ℝ) ^ 2 * (1 + r) ^ 2 =
          (4 / 2025 : ℝ) * (56 * r ^ 2 - 113 * r + 56) := by ring
    have hfac : (8 * r - 7) * (7 * r - 8) = 56 * r ^ 2 - 113 * r + 56 := by ring
    constructor <;> intro h <;> nlinarith [hdiff, h, hfac]
  rw [hpoly]
  constructor
  · intro hp
    by_cases h : r < 7 / 8
    · exact Or.inl h
    · right
      by_contra hle
      push_neg at hle
      have h1 : 0 ≤ 8 * r - 7 := by linarith
      have h2 : 7 * r - 8 ≤ 0 := by linarith
      have hnonpos : (8 * r - 7) * (7 * r - 8) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1 h2
      linarith
  · intro hdisj
    rcases hdisj with h | h
    · have h1 : 8 * r - 7 < 0 := by linarith
      have h2 : 7 * r - 8 < 0 := by linarith
      exact mul_pos_of_neg_of_neg h1 h2
    · have h1 : 0 < 8 * r - 7 := by linarith
      have h2 : 0 < 7 * r - 8 := by linarith
      exact mul_pos h1 h2

/-! ### Monotonicity of the normalized lower critical position -/

theorem middleCubicLowerCriticalPositionOfRatio_mem_Ioo {r : ℝ} (hr : 0 < r) :
    1 / 3 < middleCubicLowerCriticalPositionOfRatio r ∧
      middleCubicLowerCriticalPositionOfRatio r < 1 / 2 := by
  unfold middleCubicLowerCriticalPositionOfRatio
  set s : ℝ := Real.sqrt (r ^ 2 + r + 1)
  have hs2 : s ^ 2 = r ^ 2 + r + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  constructor
  · have hlt : s < 1 + r := by
      have hsq : s ^ 2 < (1 + r) ^ 2 := by
        rw [hs2]
        nlinarith [hr]
      exact (sq_lt_sq₀ hs_nonneg (by linarith : 0 ≤ 1 + r)).mp hsq
    linarith
  · have hgt : 2 * r + 1 < 2 * s := by
      have hsq : (2 * r + 1) ^ 2 < (2 * s) ^ 2 := by
        have h2s : (2 * s) ^ 2 = 4 * (r ^ 2 + r + 1) := by
          rw [mul_pow, hs2]
          ring
        rw [h2s]
        nlinarith
      exact (sq_lt_sq₀ (by linarith : 0 ≤ 2 * r + 1)
        (by linarith : 0 ≤ 2 * s)).mp hsq
    linarith

theorem middleCubicGapRatioOfPosition_strictMonoOn :
    StrictMonoOn middleCubicGapRatioOfPosition (Set.Ioo (1 / 3 : ℝ) (1 / 2)) := by
  intro q1 hq1 q2 hq2 hlt
  have hd1 : 0 < 1 - 2 * q1 := by linarith [hq1.2]
  have hd2 : 0 < 1 - 2 * q2 := by linarith [hq2.2]
  unfold middleCubicGapRatioOfPosition
  have hdiff :
      (3 * q2 - 1) * (1 - q2) / (1 - 2 * q2) -
        (3 * q1 - 1) * (1 - q1) / (1 - 2 * q1) =
      (q2 - q1) * (3 / 2 + 1 / (2 * (1 - 2 * q2) * (1 - 2 * q1))) := by
    have hd1' : 1 - 2 * q1 ≠ 0 := by linarith
    have hd2' : 1 - 2 * q2 ≠ 0 := by linarith
    have hd2'' : 1 - q2 * 2 ≠ 0 := by linarith
    field_simp [hd1', hd2', hd2'']
    ring
  have hpos : 0 < (q2 - q1) *
      (3 / 2 + 1 / (2 * (1 - 2 * q2) * (1 - 2 * q1))) := by
    apply mul_pos (by linarith)
    have hfrac : 0 < 1 / (2 * (1 - 2 * q2) * (1 - 2 * q1)) := by positivity
    linarith
  linarith

theorem middleCubicGapRatioOfPosition_lowerCriticalPositionOfRatio
    {r : ℝ} (hr : 0 < r) :
    middleCubicGapRatioOfPosition (middleCubicLowerCriticalPositionOfRatio r) = r := by
  have hmem := middleCubicLowerCriticalPositionOfRatio_mem_Ioo hr
  have hden : 1 - 2 * middleCubicLowerCriticalPositionOfRatio r ≠ 0 := by
    linarith [hmem.2]
  unfold middleCubicGapRatioOfPosition
  rw [div_eq_iff hden]
  unfold middleCubicLowerCriticalPositionOfRatio
  set s : ℝ := Real.sqrt (r ^ 2 + r + 1)
  have hs2 : s ^ 2 = r ^ 2 + r + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have hzero : (3 * ((2 + r - s) / 3) - 1) * (1 - (2 + r - s) / 3) -
      r * (1 - 2 * ((2 + r - s) / 3)) = 0 := by
    ring_nf
    rw [hs2]
    ring
  linarith

theorem middleCubicLowerCriticalPositionOfRatio_strictMonoOn :
    StrictMonoOn middleCubicLowerCriticalPositionOfRatio (Set.Ioi 0) := by
  intro r1 hr1 r2 hr2 hlt
  by_contra hnot
  push Not at hnot
  have hq1 := middleCubicLowerCriticalPositionOfRatio_mem_Ioo hr1
  have hq2 := middleCubicLowerCriticalPositionOfRatio_mem_Ioo hr2
  have hFle : middleCubicGapRatioOfPosition
      (middleCubicLowerCriticalPositionOfRatio r2) ≤
      middleCubicGapRatioOfPosition
      (middleCubicLowerCriticalPositionOfRatio r1) := by
    rcases hnot.lt_or_eq with hltq | heq
    · exact (middleCubicGapRatioOfPosition_strictMonoOn hq2 hq1 hltq).le
    · rw [heq]
  rw [middleCubicGapRatioOfPosition_lowerCriticalPositionOfRatio hr2,
    middleCubicGapRatioOfPosition_lowerCriticalPositionOfRatio hr1] at hFle
  linarith

/-! ### Ordered root triples: normalized gap and gap-ratio thresholds -/

theorem monicCubic_normalizedCriticalGap_eq_gapRatio
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicCriticalPointGap A B / (w - u) =
      middleCubicNormalizedGapOfRatio (monicCubicRootGapRatio u v w) := by
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have huw : u < w := huv.trans hvw
  have ha : 0 < v - u := sub_pos.mpr huv
  have hb : 0 < w - v := sub_pos.mpr hvw
  set r : ℝ := monicCubicRootGapRatio u v w with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    unfold monicCubicRootGapRatio
    exact div_pos hb ha
  have hD : A ^ 2 - 3 * B = (v - u) ^ 2 * (r ^ 2 + r + 1) := by
    rw [monicCubic_criticalDiscriminant_eq_adjacentGaps h, hrdef]
    unfold monicCubicRootGapRatio
    field_simp [ha.ne']
    ring
  have hsqrtD : Real.sqrt (A ^ 2 - 3 * B) =
      (v - u) * Real.sqrt (r ^ 2 + r + 1) := by
    rw [hD, Real.sqrt_mul (sq_nonneg (v - u)), Real.sqrt_sq ha.le]
  have hwu_eq : w - u = (v - u) * (1 + r) := by
    rw [hrdef]
    unfold monicCubicRootGapRatio
    field_simp [ha.ne']
    ring
  have h1r : 0 < 1 + r := by linarith
  rw [monicCubicCriticalPointGap_eq, hsqrtD, hwu_eq]
  unfold middleCubicNormalizedGapOfRatio
  field_simp [ha.ne', h1r.ne']

theorem monicCubic_normalizedCriticalGap_ge_26_45_iff
    (h : IsOrderedRootTriple A B C u v w) :
    26 / 45 ≤ monicCubicCriticalPointGap A B / (w - u) ↔
      monicCubicRootGapRatio u v w ≤ 7 / 8 ∨
        8 / 7 ≤ monicCubicRootGapRatio u v w := by
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have hrpos : 0 < monicCubicRootGapRatio u v w := by
    unfold monicCubicRootGapRatio
    exact div_pos (sub_pos.mpr hvw) (sub_pos.mpr huv)
  rw [monicCubic_normalizedCriticalGap_eq_gapRatio h]
  exact middleCubicNormalizedGapOfRatio_ge_26_45_iff hrpos

theorem monicCubic_normalizedCriticalGap_gt_26_45_iff
    (h : IsOrderedRootTriple A B C u v w) :
    26 / 45 < monicCubicCriticalPointGap A B / (w - u) ↔
      monicCubicRootGapRatio u v w < 7 / 8 ∨
        8 / 7 < monicCubicRootGapRatio u v w := by
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have hrpos : 0 < monicCubicRootGapRatio u v w := by
    unfold monicCubicRootGapRatio
    exact div_pos (sub_pos.mpr hvw) (sub_pos.mpr huv)
  rw [monicCubic_normalizedCriticalGap_eq_gapRatio h]
  exact middleCubicNormalizedGapOfRatio_gt_26_45_iff hrpos

theorem monicCubic_normalizedCriticalGap_ge_three_fifths_iff
    (h : IsOrderedRootTriple A B C u v w) :
    3 / 5 ≤ monicCubicCriticalPointGap A B / (w - u) ↔
      0 ≤ 19 * monicCubicRootGapRatio u v w ^ 2 -
        62 * monicCubicRootGapRatio u v w + 19 := by
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have hrpos : 0 < monicCubicRootGapRatio u v w := by
    unfold monicCubicRootGapRatio
    exact div_pos (sub_pos.mpr hvw) (sub_pos.mpr huv)
  rw [monicCubic_normalizedCriticalGap_eq_gapRatio h]
  exact middleCubicNormalizedGapOfRatio_ge_three_fifths_iff hrpos

theorem monicCubic_normalizedLowerCriticalPosition_lt_iff_gapRatio_lt
    (h : IsOrderedRootTriple A B C u v w) {q0 : ℝ}
    (hq0_lo : 1 / 3 < q0) (hq0_hi : q0 < 1 / 2) :
    monicCubicNormalizedLowerCriticalPosition A B u v < q0 ↔
      monicCubicRootGapRatio u v w < middleCubicGapRatioOfPosition q0 := by
  have hform := (monicCubic_criticalPoints_gapRatio_formula h).1
  have hrpos : 0 < monicCubicRootGapRatio u v w := by
    unfold monicCubicRootGapRatio
    exact div_pos (sub_pos.mpr h.2.2.2.2) (sub_pos.mpr h.2.2.2.1)
  have hqmem : monicCubicNormalizedLowerCriticalPosition A B u v ∈
      Set.Ioo (1 / 3 : ℝ) (1 / 2) := by
    rw [hform]
    exact middleCubicLowerCriticalPositionOfRatio_mem_Ioo hrpos
  have hq0mem : q0 ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2) := ⟨hq0_lo, hq0_hi⟩
  rw [monicCubic_rootGapRatio_eq_of_normalizedLowerCriticalPosition h]
  exact (middleCubicGapRatioOfPosition_strictMonoOn.lt_iff_lt hqmem hq0mem).symm

theorem middleCubicGapRatioOfPosition_three_sevenths :
    middleCubicGapRatioOfPosition (3 / 7) = 8 / 7 := by
  unfold middleCubicGapRatioOfPosition
  norm_num

theorem monicCubic_normalizedLowerCriticalPosition_lt_three_sevenths_iff
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicNormalizedLowerCriticalPosition A B u v < 3 / 7 ↔
      monicCubicRootGapRatio u v w < 8 / 7 := by
  have hiff := monicCubic_normalizedLowerCriticalPosition_lt_iff_gapRatio_lt
    h (q0 := 3 / 7) (by norm_num) (by norm_num)
  rw [middleCubicGapRatioOfPosition_three_sevenths] at hiff
  exact hiff

theorem middleCubicGapRatioOfPosition_four_ninths :
    middleCubicGapRatioOfPosition (4 / 9) = 5 / 3 := by
  unfold middleCubicGapRatioOfPosition
  norm_num

theorem monicCubic_normalizedLowerCriticalPosition_lt_four_ninths_iff
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicNormalizedLowerCriticalPosition A B u v < 4 / 9 ↔
      monicCubicRootGapRatio u v w < 5 / 3 := by
  have hiff := monicCubic_normalizedLowerCriticalPosition_lt_iff_gapRatio_lt
    h (q0 := 4 / 9) (by norm_num) (by norm_num)
  rw [middleCubicGapRatioOfPosition_four_ninths] at hiff
  exact hiff

theorem middleCubicGapRatioOfPosition_two_fifths :
    middleCubicGapRatioOfPosition (2 / 5) = 3 / 5 := by
  unfold middleCubicGapRatioOfPosition
  norm_num

theorem monicCubic_normalizedLowerCriticalPosition_lt_two_fifths_iff
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicNormalizedLowerCriticalPosition A B u v < 2 / 5 ↔
      monicCubicRootGapRatio u v w < 3 / 5 := by
  have hiff := monicCubic_normalizedLowerCriticalPosition_lt_iff_gapRatio_lt
    h (q0 := 2 / 5) (by norm_num) (by norm_num)
  rw [middleCubicGapRatioOfPosition_two_fifths] at hiff
  exact hiff

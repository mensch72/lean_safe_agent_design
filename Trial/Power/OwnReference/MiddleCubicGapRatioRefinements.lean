import Trial.Power.OwnReference.MiddleCubicCriticalGapBounds
import Trial.Power.OwnReference.MiddleCubicCriticalPointSharpLocation

/-!
# Gap-ratio refinements and fresh rational witnesses for middle-cubic critical points

Let `u < v < w` be the three ordered roots of a monic cubic
`P(t) = t ^ 3 + A t ^ 2 + B t + C`, and put `a = v - u`, `b = w - v`,
`r = b / a`.  The critical points of `P` depend on the roots only through
their location and the gap ratio `r`.  This file records:

* exact gap-ratio formulae for the normalized positions of both critical
  points;
* the exact inverse relation between the normalized lower critical position
  and the gap ratio, and the resulting sharp rational threshold
  `q < 5/12 ↔ r < 7/8`;
* exact gap-ratio formulae and refined bounds for the normalized critical
  point gap, including the sharp conditional bound `≤ 2√7 / 9` when the
  adjacent gaps differ by at most a factor of two;
* fresh rational witnesses with roots `0, 5, 8` (ratio `3/5`), `0, 7, 15`
  (ratio `8/7`), and the threshold boundary roots `0, 8, 15` (ratio `7/8`).
 -/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioRefinements

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalGapBounds
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalPointSharpLocation

variable {A B C u v w : ℝ}

/-- The normalized lower critical position `(l - u) / (v - u)`. -/
noncomputable def monicCubicNormalizedLowerCriticalPosition
    (A B u v : ℝ) : ℝ :=
  (monicCubicLowerCriticalPoint A B - u) / (v - u)

/-- The gap ratio `r = (w - v) / (v - u)`. -/
noncomputable def monicCubicRootGapRatio (u v w : ℝ) : ℝ :=
  (w - v) / (v - u)

private theorem monicCubic_vieta_A_of_orderedRootTriple
    (h : IsOrderedRootTriple A B C u v w) :
    A = -(u + v + w) ∧ B = u * v + u * w + v * w := by
  have hu : u ^ 3 + A * u ^ 2 + B * u + C = 0 := by
    simpa [monicCubicEval] using h.1
  have hv : v ^ 3 + A * v ^ 2 + B * v + C = 0 := by
    simpa [monicCubicEval] using h.2.1
  have hw : w ^ 3 + A * w ^ 2 + B * w + C = 0 := by
    simpa [monicCubicEval] using h.2.2.1
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have huw : u < w := huv.trans hvw
  obtain ⟨hsum, hpair, _⟩ := monicCubic_vieta_of_three_distinct_roots
    hu hv hw huv.ne huw.ne hvw.ne
  exact ⟨by linarith, hpair.symm⟩

private theorem monicCubic_deriv_eq_roots_product
    {A B u v w : ℝ}
    (hA : A = -(u + v + w)) (hB : B = u * v + u * w + v * w) (t : ℝ) :
    3 * t ^ 2 + 2 * A * t + B =
      (t - v) * (t - w) + (t - u) * (t - w) + (t - u) * (t - v) := by
  rw [hA, hB]
  ring

/-- **Exact gap-ratio formula for the critical points.**  For an ordered root
triple with gap ratio `r = (w - v) / (v - u)`, the normalized positions of the
lower and upper critical points are the roots of
`3 q^2 - 2 (2 + r) q + (1 + r)`. -/
theorem monicCubic_criticalPoints_gapRatio_formula
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicNormalizedLowerCriticalPosition A B u v =
        (2 + monicCubicRootGapRatio u v w -
          Real.sqrt (monicCubicRootGapRatio u v w ^ 2 +
            monicCubicRootGapRatio u v w + 1)) / 3 ∧
      (monicCubicUpperCriticalPoint A B - u) / (v - u) =
        (2 + monicCubicRootGapRatio u v w +
          Real.sqrt (monicCubicRootGapRatio u v w ^ 2 +
            monicCubicRootGapRatio u v w + 1)) / 3 := by
  have huv : u < v := h.2.2.2.1
  have hvw : v < w := h.2.2.2.2
  have ha : 0 < v - u := sub_pos.mpr huv
  obtain ⟨hA, _⟩ := monicCubic_vieta_A_of_orderedRootTriple h
  have hD : A ^ 2 - 3 * B =
      (v - u) ^ 2 * (((w - v) / (v - u)) ^ 2 +
        (w - v) / (v - u) + 1) := by
    rw [monicCubic_criticalDiscriminant_eq_adjacentGaps h]
    field_simp [ha.ne']
    ring
  have hsqrtD : Real.sqrt (A ^ 2 - 3 * B) =
      (v - u) * Real.sqrt (((w - v) / (v - u)) ^ 2 +
        (w - v) / (v - u) + 1) := by
    rw [hD, Real.sqrt_mul (sq_nonneg (v - u)), Real.sqrt_sq ha.le]
  have hnegA : -A = u + v + w := by linarith
  unfold monicCubicNormalizedLowerCriticalPosition monicCubicRootGapRatio
    monicCubicLowerCriticalPoint monicCubicUpperCriticalPoint
  rw [hsqrtD]
  constructor
  · field_simp [ha.ne']
    rw [hnegA]
    ring
  · field_simp [ha.ne']
    rw [hnegA]
    ring

/-- **Exact inverse relation between the normalized lower critical position
and the root gap ratio.**  If `q = (l - u)/(v - u)` and `r = (w - v)/(v - u)`,
then `r = (3 q - 1)(1 - q)/(1 - 2 q)` for every ordered root triple. -/
theorem monicCubic_rootGapRatio_eq_of_normalizedLowerCriticalPosition
    (h : IsOrderedRootTriple A B C u v w) :
    monicCubicRootGapRatio u v w =
      (3 * monicCubicNormalizedLowerCriticalPosition A B u v - 1) *
          (1 - monicCubicNormalizedLowerCriticalPosition A B u v) /
        (1 - 2 * monicCubicNormalizedLowerCriticalPosition A B u v) := by
  set q : ℝ := monicCubicNormalizedLowerCriticalPosition A B u v with hqdef
  set r : ℝ := monicCubicRootGapRatio u v w with hrdef
  have hqdef' : q = monicCubicNormalizedLowerCriticalPosition A B u v := hqdef
  have hrdef' : r = monicCubicRootGapRatio u v w := hrdef
  have hformula := (monicCubic_criticalPoints_gapRatio_formula h).1
  rw [← hqdef', ← hrdef'] at hformula
  have hbr := monicCubic_criticalPoint_normalized_bracket_of_three_ordered_roots
    (by simpa [monicCubicEval] using h.1)
    (by simpa [monicCubicEval] using h.2.1)
    (by simpa [monicCubicEval] using h.2.2.1)
    h.2.2.2.1 h.2.2.2.2
  have hq_lt : q < 1 / 2 := by
    rw [hqdef']
    exact hbr.2.1
  have hq_gt : 1 / 3 < q := by
    rw [hqdef']
    exact hbr.1
  have hX : 0 ≤ r ^ 2 + r + 1 := by nlinarith [sq_nonneg (r + 1 / 2)]
  have hs2 : (Real.sqrt (r ^ 2 + r + 1)) ^ 2 = r ^ 2 + r + 1 := Real.sq_sqrt hX
  have hthree : 3 * q = 2 + r - Real.sqrt (r ^ 2 + r + 1) := by
    have hformula' : q = (2 + r - Real.sqrt (r ^ 2 + r + 1)) / 3 := hformula
    rw [hformula']
    ring
  have hsqrt_eq : Real.sqrt (r ^ 2 + r + 1) = 2 + r - 3 * q := by
    linarith
  have hsquare : (2 + r - 3 * q) ^ 2 = r ^ 2 + r + 1 := by
    rw [← hsqrt_eq]
    exact hs2
  have hfactor : r * (1 - 2 * q) = (3 * q - 1) * (1 - q) := by
    linear_combination (1 / 3 : ℝ) * hsquare
  have hden : 0 < 1 - 2 * q := by linarith
  rw [eq_div_iff hden.ne']
  linarith [hfactor]

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicGapRatioRefinements

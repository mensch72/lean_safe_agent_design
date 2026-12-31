import Trial.Power.OwnReference.MiddleCubicFourthOrderStatics
import Trial.Power.OwnReference.StockOwnMiddleCubicRootCurvature

/-!
# Quantitative critical-point gap bounds for a monic cubic

If `u < v < w` are the roots of `t³ + A t² + B t + C`, put
`a = v - u` and `b = w - v`.  Vieta's formulas give the critical discriminant
as `a² + ab + b²`.  Consequently it lies between `3/4 (w-u)²` and `(w-u)²`,
with the upper inequality strict.  Since the distance between the two critical
points is `2/3` times the square root of this discriminant, that distance is
between `√3/3 (w-u)` and `2/3 (w-u)`, with sharp constants and a strict
upper inequality for distinct roots.  The final theorems record the equally
spaced and double-root factorizations that attain the lower and upper constants
respectively.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalGapBounds

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics

private theorem coefficient_identities_of_isOrderedRootTriple
    {A B C u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
    A = -(u + v + w) ∧ B = u * v + u * w + v * w := by
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  have huw : u < w := huv.trans hvw
  obtain ⟨hsum, hpair, _⟩ := monicCubic_vieta_of_three_distinct_roots
    (by simpa [monicCubicEval] using hu)
    (by simpa [monicCubicEval] using hv)
    (by simpa [monicCubicEval] using hw)
    huv.ne huw.ne hvw.ne
  exact ⟨by linarith, hpair.symm⟩

/-- The critical discriminant in terms of the two adjacent root gaps. -/
theorem monicCubic_criticalDiscriminant_eq_adjacentGaps
    {A B C u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
    A ^ 2 - 3 * B =
      (v - u) ^ 2 + (v - u) * (w - v) + (w - v) ^ 2 := by
  obtain ⟨hA, hB⟩ := coefficient_identities_of_isOrderedRootTriple h
  rw [hA, hB]
  ring

/-- The critical discriminant has sharp lower and upper bounds in terms of
the total root gap.  The upper bound is strict for three distinct roots. -/
theorem monicCubic_criticalDiscriminant_bounds
    {A B C u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
    (3 / 4 : ℝ) * (w - u) ^ 2 ≤ A ^ 2 - 3 * B ∧
      A ^ 2 - 3 * B < (w - u) ^ 2 := by
  rw [monicCubic_criticalDiscriminant_eq_adjacentGaps h]
  have ha : 0 < v - u := sub_pos.mpr h.2.2.2.1
  have hb : 0 < w - v := sub_pos.mpr h.2.2.2.2
  constructor
  · nlinarith [sq_nonneg ((v - u) - (w - v))]
  · nlinarith [mul_pos ha hb]

/-- Sharp quantitative separation of the two critical points.  The lower
constant is attained for equally spaced roots; the upper constant is attained
in the double-root boundary case recorded below. -/
theorem monicCubicCriticalPointGap_bounds
    {A B C u v w : ℝ} (h : IsOrderedRootTriple A B C u v w) :
    (Real.sqrt 3 / 3) * (w - u) ≤ monicCubicCriticalPointGap A B ∧
      monicCubicCriticalPointGap A B < (2 / 3 : ℝ) * (w - u) := by
  have hD := monicCubic_criticalDiscriminant_bounds h
  have hDnonneg : 0 ≤ A ^ 2 - 3 * B :=
    (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * (w - u) ^ 2).trans hD.1
  have htotal : 0 ≤ w - u :=
    sub_nonneg.mpr (h.2.2.2.1.trans h.2.2.2.2).le
  constructor
  · rw [monicCubicCriticalPointGap_eq]
    have hs3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    have hsD : (Real.sqrt (A ^ 2 - 3 * B)) ^ 2 = A ^ 2 - 3 * B :=
      Real.sq_sqrt hDnonneg
    have hsquare :
        (Real.sqrt 3 * (w - u)) ^ 2 ≤
          (2 * Real.sqrt (A ^ 2 - 3 * B)) ^ 2 := by
      calc
        (Real.sqrt 3 * (w - u)) ^ 2 =
            (Real.sqrt 3) ^ 2 * (w - u) ^ 2 := by ring
        _ = 3 * (w - u) ^ 2 := by rw [hs3]
        _ ≤ 4 * (A ^ 2 - 3 * B) := by linarith [hD.1]
        _ = 4 * (Real.sqrt (A ^ 2 - 3 * B)) ^ 2 := by rw [hsD]
        _ = (2 * Real.sqrt (A ^ 2 - 3 * B)) ^ 2 := by ring
    have hroot : Real.sqrt 3 * (w - u) ≤
        2 * Real.sqrt (A ^ 2 - 3 * B) :=
      (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) htotal)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).1 hsquare
    linarith
  · rw [monicCubicCriticalPointGap_eq]
    have hs : Real.sqrt (A ^ 2 - 3 * B) < w - u := by
      have hsqrt := Real.sqrt_lt_sqrt hDnonneg hD.2
      rwa [Real.sqrt_sq htotal] at hsqrt
    linarith

/-- The polynomial with roots `u`, `u+d`, and `u+2d`, in monic coefficients. -/
theorem monicCubicEval_equallySpaced_factor (u d t : ℝ) :
    monicCubicEval (-(3 * u + 3 * d)) (3 * u ^ 2 + 6 * u * d + 2 * d ^ 2)
        (-(u * (u + d) * (u + 2 * d))) t =
      (t - u) * (t - (u + d)) * (t - (u + 2 * d)) := by
  unfold monicCubicEval
  ring

/-- Equally spaced roots attain the lower critical-gap constant. -/
theorem monicCubicCriticalPointGap_eq_lower_of_equallySpaced
    (u d : ℝ) (hd : 0 ≤ d) :
    monicCubicCriticalPointGap (-(3 * u + 3 * d))
        (3 * u ^ 2 + 6 * u * d + 2 * d ^ 2) =
      (Real.sqrt 3 / 3) * ((u + 2 * d) - u) := by
  rw [monicCubicCriticalPointGap_eq]
  rw [show (-(3 * u + 3 * d)) ^ 2 -
      3 * (3 * u ^ 2 + 6 * u * d + 2 * d ^ 2) = 3 * d ^ 2 by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hd]
  ring

/-- The polynomial with a double root `u` and a simple root `w`. -/
theorem monicCubicEval_doubleRoot_factor (u w t : ℝ) :
    monicCubicEval (-(2 * u + w)) (u ^ 2 + 2 * u * w) (-(u ^ 2 * w)) t =
      (t - u) ^ 2 * (t - w) := by
  unfold monicCubicEval
  ring

/-- The double-root boundary case attains the upper critical-gap constant. -/
theorem monicCubicCriticalPointGap_eq_upper_of_doubleRoot
    (u w : ℝ) (huw : u ≤ w) :
    monicCubicCriticalPointGap (-(2 * u + w)) (u ^ 2 + 2 * u * w) =
      (2 / 3 : ℝ) * (w - u) := by
  rw [monicCubicCriticalPointGap_eq]
  rw [show (-(2 * u + w)) ^ 2 - 3 * (u ^ 2 + 2 * u * w) = (w - u) ^ 2 by ring]
  rw [Real.sqrt_sq (sub_nonneg.mpr huw)]

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicCriticalGapBounds

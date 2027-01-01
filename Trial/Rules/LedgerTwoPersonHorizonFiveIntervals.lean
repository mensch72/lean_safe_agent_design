import Mathlib
import Trial.Rules.LedgerTwoPersonQuadraticEnvelope
import Trial.Rules.LedgerTwoPersonSaturationThree
import Trial.Rules.LedgerTwoPersonSlack

/-!
# Rational certificates for the horizon-five two-person radial value

The terminal bound is the maximum of the trivial absolute-value bound and the
tangent to the exact horizon-two formula at `1 / 2`.  The tangent inequality is
certified by one square.  Reduced offers then give fully explicit lower bounds
at horizons three, four, and five.  We also record the quadratic upper bound
and the exact large-offset ray.
-/

namespace SafeAgents.Rough.HorizonFiveIntervals

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonThreeStep
open SafeAgents.Ledger.TwoPersonQuadraticEnvelope
open SafeAgents.Ledger.TwoPersonLargeOffset
open SafeAgents.Ledger.TwoPersonSlack

noncomputable section

/-- The tangent to the exact unit-gain horizon-two formula at `t = 1 / 2`. -/
noncomputable def tangentLower (t : ℝ) : ℝ :=
  threeConstant + (Real.sqrt 2 - 1) * (t - 1 / 2)

/-- A rational-arithmetic-friendly lower bound for the horizon-two formula. -/
noncomputable def radialTwoLower (h : ℝ) : ℝ :=
  max |h| (tangentLower |h|)

lemma sqrt_two_ge_four_thirds : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
  apply (Real.le_sqrt (by norm_num) (by norm_num)).2
  norm_num

/-- The tangent certificate on the nonsaturated branch.  After clearing the
two square roots, its squared form is exactly `2 * (t - 1/2)^2 ≥ 0`. -/
lemma tangentLower_le_two_formula_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tangentLower t ≤ 4 - t - 2 * Real.sqrt (3 - 2 * t) := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ 3 - 2 * t := by linarith
  have hr2 : (Real.sqrt (3 - 2 * t)) ^ 2 = 3 - 2 * t := Real.sq_sqrt hr0
  have hleft0 : 0 ≤ 2 * Real.sqrt (3 - 2 * t) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hright0 : 0 ≤ Real.sqrt 2 * (5 / 2 - t) :=
    mul_nonneg hs0 (by linarith)
  have hsq : (2 * Real.sqrt (3 - 2 * t)) ^ 2 ≤
      (Real.sqrt 2 * (5 / 2 - t)) ^ 2 := by
    simp only [mul_pow, hs2, hr2]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hmain := (sq_le_sq₀ hleft0 hright0).1 hsq
  dsimp only [tangentLower, threeConstant]
  nlinarith

/-- Beyond the nonsaturated branch, the tangent is below the identity. -/
lemma tangentLower_le_self_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    tangentLower t ≤ t := by
  have hs := sqrt_two_ge_four_thirds
  have hs2 := sqrt_two_lt_two.le
  have hprod : 0 ≤ (2 - Real.sqrt 2) * (t - 1) :=
    mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr ht)
  dsimp only [tangentLower, threeConstant]
  nlinarith

/-- The tangent is a global lower bound for the exact horizon-two formula. -/
lemma tangentLower_le_radialTwoFormula (h : ℝ) :
    tangentLower |h| ≤ radialTwoFormula 1 h := by
  unfold radialTwoFormula
  split_ifs with ht
  · norm_num only [div_one, mul_one, one_mul]
    exact tangentLower_le_two_formula_of_mem (abs_nonneg h) ht
  · exact tangentLower_le_self_of_one_le (le_of_not_ge ht)

/-- The combined absolute-value/tangent certificate. -/
lemma radialTwoLower_le_radialTwoFormula (h : ℝ) :
    radialTwoLower h ≤ radialTwoFormula 1 h := by
  apply max_le
  · exact abs_le_radialTwoFormula_one h
  · exact tangentLower_le_radialTwoFormula h

/-- The false-action continuation in reduced offer coordinates. -/
def branchFalse (D : ℝ × ℝ) (x : ReducedVector) : ℝ × ℝ :=
  (D.1 + (1 - x 0) * x 1, D.2 + (1 - x 0) * x 2)

/-- The true-action continuation in reduced offer coordinates. -/
def branchTrue (D : ℝ × ℝ) (x : ReducedVector) : ℝ × ℝ :=
  (D.1 + -(x 0 * x 1), D.2 + -(x 0 * x 2))

lemma mid_branchFalse (D : ℝ × ℝ) (x : ReducedVector) :
    mid (branchFalse D x) = mid D + (1 - x 0) * (x 1 + x 2) / 2 := by
  simp only [mid, branchFalse]
  ring

lemma mid_branchTrue (D : ℝ × ℝ) (x : ReducedVector) :
    mid (branchTrue D x) = mid D - x 0 * (x 1 + x 2) / 2 := by
  simp only [mid, branchTrue]
  ring

lemma halfDiff_branchFalse (D : ℝ × ℝ) (x : ReducedVector) :
    halfDiff (branchFalse D x) = halfDiff D + (1 - x 0) * (x 1 - x 2) / 2 := by
  simp only [halfDiff, branchFalse]
  ring

lemma halfDiff_branchTrue (D : ℝ × ℝ) (x : ReducedVector) :
    halfDiff (branchTrue D x) = halfDiff D - x 0 * (x 1 - x 2) / 2 := by
  simp only [halfDiff, branchTrue]
  ring

/-- Terminal, three-step, four-step, and five-step explicit lower certificates. -/
noncomputable def stateTwoLower (D : ℝ × ℝ) : ℝ :=
  mid D + radialTwoLower (halfDiff D)

noncomputable def stateThreeLower (D : ℝ × ℝ) (x : ReducedVector) : ℝ :=
  min (stateTwoLower (branchFalse D x)) (stateTwoLower (branchTrue D x))

noncomputable def stateFourLower (D : ℝ × ℝ) (x yF yT : ReducedVector) : ℝ :=
  min (stateThreeLower (branchFalse D x) yF)
    (stateThreeLower (branchTrue D x) yT)

noncomputable def stateFiveLower (D : ℝ × ℝ)
    (x yF yT zFF zFT zTF zTT : ReducedVector) : ℝ :=
  min (stateFourLower (branchFalse D x) yF zFF zFT)
    (stateFourLower (branchTrue D x) yT zTF zTT)

lemma stateTwoLower_le_value_two (D : ℝ × ℝ) :
    stateTwoLower D ≤ value 1 2 D := by
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
  simpa [stateTwoLower] using add_le_add_right (radialTwoLower_le_radialTwoFormula (halfDiff D)) (mid D)

lemma vectorValue_mem_nextValues (n : ℕ) (D : ℝ × ℝ) (x : ReducedVector)
    (hx : Valid 1 x) :
    vectorValue (value 1 n) D x ∈ nextValues 1 (value 1 n) D := by
  rw [nextValues_eq_shiftValues 1 (by norm_num)]
  rw [ReducedVector.shiftValues_eq_image_vectorValue]
  exact ⟨x, hx, rfl⟩

lemma vectorValue_le_value_succ (n : ℕ) (D : ℝ × ℝ) (x : ReducedVector)
    (hx : Valid 1 x) :
    vectorValue (value 1 n) D x ≤ value 1 (n + 1) D := by
  change vectorValue (value 1 n) D x ≤ sSup (nextValues 1 (value 1 n) D)
  exact le_csSup (nextValues_bddAbove (by norm_num) n D)
    (vectorValue_mem_nextValues n D x hx)

lemma stateThreeLower_le_value_three (D : ℝ × ℝ) (x : ReducedVector)
    (hx : Valid 1 x) : stateThreeLower D x ≤ value 1 3 D := by
  have hsup := vectorValue_le_value_succ 2 D x hx
  norm_num only [Nat.reduceAdd] at hsup
  change min (value 1 2 (branchFalse D x)) (value 1 2 (branchTrue D x)) ≤
    value 1 3 D at hsup
  exact (min_le_min (stateTwoLower_le_value_two _) (stateTwoLower_le_value_two _)).trans hsup

lemma stateFourLower_le_value_four (D : ℝ × ℝ) (x yF yT : ReducedVector)
    (hx : Valid 1 x) (hyF : Valid 1 yF) (hyT : Valid 1 yT) :
    stateFourLower D x yF yT ≤ value 1 4 D := by
  have hsup := vectorValue_le_value_succ 3 D x hx
  norm_num only [Nat.reduceAdd] at hsup
  change min (value 1 3 (branchFalse D x)) (value 1 3 (branchTrue D x)) ≤
    value 1 4 D at hsup
  exact (min_le_min (stateThreeLower_le_value_three _ _ hyF)
    (stateThreeLower_le_value_three _ _ hyT)).trans hsup

lemma stateFiveLower_le_value_five (D : ℝ × ℝ)
    (x yF yT zFF zFT zTF zTT : ReducedVector)
    (hx : Valid 1 x) (hyF : Valid 1 yF) (hyT : Valid 1 yT)
    (hzFF : Valid 1 zFF) (hzFT : Valid 1 zFT)
    (hzTF : Valid 1 zTF) (hzTT : Valid 1 zTT) :
    stateFiveLower D x yF yT zFF zFT zTF zTT ≤ value 1 5 D := by
  have hsup := vectorValue_le_value_succ 4 D x hx
  norm_num only [Nat.reduceAdd] at hsup
  change min (value 1 4 (branchFalse D x)) (value 1 4 (branchTrue D x)) ≤
    value 1 5 D at hsup
  exact (min_le_min
    (stateFourLower_le_value_four _ _ _ _ hyF hzFF hzFT)
    (stateFourLower_le_value_four _ _ _ _ hyT hzTF hzTT)).trans hsup

/-- The recursive quadratic majorant at horizon five. -/
theorem radialValue_five_le_quadratic (h : ℝ) :
    radialValue 1 5 h ≤ 4 / 9 * h ^ 2 + 43 / 48 := by
  have H := value_le_quadraticEnvelope 5 (by norm_num) (h, -h)
  convert H using 1 <;>
    norm_num [radialValue, mid, halfDiff, radialBound] <;> ring

/-- On the large-offset ray the horizon-five value is exact. -/
theorem radialValue_five_eq_abs_of_five_half_le {h : ℝ} (hh : 5 / 2 ≤ |h|) :
    radialValue 1 5 h = |h| := by
  apply radialValue_eq_abs_of_slack (by norm_num) 5 h
  norm_num only [Nat.cast_ofNat, mul_one]
  linarith

/-- An explicit exact evaluation on the large-offset ray. -/
theorem radialValue_five_three : radialValue 1 5 3 = 3 := by
  rw [radialValue_five_eq_abs_of_five_half_le (by norm_num : (5 / 2 : ℝ) ≤ |(3 : ℝ)|)]
  norm_num

/-- The negative boundary point is exact as well. -/
theorem radialValue_five_neg_five_half :
    radialValue 1 5 (-5 / 2) = 5 / 2 := by
  rw [radialValue_five_eq_abs_of_five_half_le (by norm_num : (5 / 2 : ℝ) ≤ |(-5 / 2 : ℝ)|)]
  norm_num

end
end SafeAgents.Rough.HorizonFiveIntervals

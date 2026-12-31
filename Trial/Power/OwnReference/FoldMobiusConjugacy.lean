import Trial.Power.OwnReference.FoldMobiusLoci
import Trial.Power.OwnReference.FoldThresholdMobiusComposition

/-!
# Complementary conjugacy and scaling laws for the fold argument maps

The merged development records the four upper/lower compositions and the
unit-parameter specialisations.  This file develops the complementary
compositions with `foldPhi` and `foldTau`, their two-step consequences, and
the way output scaling intertwines with coordinate negation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldMobiusConjugacy

open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusAlgebra
open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusLoci
open SafeAgents.StockChain.OwnFixedPoint.FoldMobiusComposition

variable {L c x : ℝ}

/-- The lower argument map unwinds the reciprocal involution by multiplication
by the original coordinate. -/
lemma foldLowerArgMap_comp_foldPhi (hxm : x ≠ -1) :
    foldLowerArgMap L (foldPhi x) = L * x := by
  calc
    foldLowerArgMap L (foldPhi x) = L * foldPhi (foldPhi x) :=
      foldLowerArgMap_eq_mul_foldPhi _ _
    _ = L * x := by rw [foldPhi_foldPhi hxm]

/-- The upper argument map after the order-four map is the negated reciprocal
scaled by the parameter. -/
lemma foldUpperArgMap_comp_foldTau (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    foldUpperArgMap L (foldTau x) = -L / x := by
  calc
    foldUpperArgMap L (foldTau x) = L * foldTau (foldTau x) :=
      foldUpperArgMap_eq_mul_foldTau _ _
    _ = L * (-x⁻¹) := by rw [foldTau_foldTau hx0 hx1]
    _ = -L / x := by ring

/-- The two complementary upper compositions differ exactly by a sign. -/
lemma foldUpperArgMap_comp_foldTau_eq_neg_comp_foldPhi
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L (foldTau x) = -foldUpperArgMap L (foldPhi x) := by
  rw [foldUpperArgMap_comp_foldTau hx0 hx1,
    foldUpperArgMap_comp_foldPhi hx0 hxm]
  ring

/-- The two complementary lower compositions differ exactly by a sign. -/
lemma foldLowerArgMap_comp_foldTau_eq_neg_comp_foldPhi
    (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldLowerArgMap L (foldTau x) = -foldLowerArgMap L (foldPhi x) := by
  rw [foldLowerArgMap_comp_foldTau hx1, foldLowerArgMap_comp_foldPhi hxm]
  ring

/-- Two order-four steps interchange the upper map with the negated lower map. -/
lemma foldUpperArgMap_comp_foldTau_foldTau
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm : x ≠ -1) :
    foldUpperArgMap L (foldTau (foldTau x)) = -foldLowerArgMap L x := by
  rw [foldTau_foldTau hx0 hx1]
  rw [← foldLowerArgMap_eq_upperArgMap_neg L x⁻¹]
  rw [foldLowerArgMap_inv hx0 hxm]

/-- Two order-four steps interchange the lower map with the negated upper map. -/
lemma foldLowerArgMap_comp_foldTau_foldTau
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    foldLowerArgMap L (foldTau (foldTau x)) = -foldUpperArgMap L x := by
  rw [foldTau_foldTau hx0 hx1]
  rw [← foldUpperArgMap_eq_lowerArgMap_neg L x⁻¹]
  rw [foldUpperArgMap_inv hx0 hx1]

/-- Output scaling of the upper argument map is linear in its parameter. -/
lemma foldUpperArgMap_scale (c L x : ℝ) :
    foldUpperArgMap (c * L) x = c * foldUpperArgMap L x := by
  unfold foldUpperArgMap
  ring

/-- Output scaling of the lower argument map is linear in its parameter. -/
lemma foldLowerArgMap_scale (c L x : ℝ) :
    foldLowerArgMap (c * L) x = c * foldLowerArgMap L x := by
  unfold foldLowerArgMap
  ring

/-- Output scaling commutes with the upper/lower negation conjugacy. -/
lemma foldUpperArgMap_scale_neg (c L x : ℝ) :
    foldUpperArgMap (c * L) (-x) = c * foldLowerArgMap L x := by
  rw [foldUpperArgMap_scale]
  have h := foldUpperArgMap_eq_lowerArgMap_neg L (-x)
  simpa using congrArg (fun y : ℝ => c * y) h

/-- Output scaling commutes with the lower/upper negation conjugacy. -/
lemma foldLowerArgMap_scale_neg (c L x : ℝ) :
    foldLowerArgMap (c * L) (-x) = c * foldUpperArgMap L x := by
  rw [foldLowerArgMap_scale]
  have h := foldLowerArgMap_eq_upperArgMap_neg L (-x)
  simpa using congrArg (fun y : ℝ => c * y) h

end SafeAgents.StockChain.OwnFixedPoint.FoldMobiusConjugacy

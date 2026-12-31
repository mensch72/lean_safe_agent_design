import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Trial.Power.OwnReference.StockOwnMiddleCubicComparativeStatics

/-!
# Second-order statics of the middle-cubic critical points

On the nonnegative critical-discriminant branch, the square-root term in the
two critical-point formulas is strictly concave in the linear coefficient.
Consequently the lower critical point is strictly convex and the upper one is
strictly concave.  The midpoint corollaries are explicit second-difference
inequalities, complementing the merged first-order comparative statics.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicSecondOrderStatics

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation

/-- The feasible linear-coefficient domain is an interval. -/
lemma criticalCoefficientDomain_eq_Iic (A : ℝ) :
    {B : ℝ | 0 ≤ A ^ 2 - 3 * B} = Set.Iic (A ^ 2 / 3) := by
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  constructor <;> intro h <;> linarith

/-- The lower critical point is strictly convex in the linear coefficient on
the nonnegative critical-discriminant branch. -/
theorem strictConvexOn_monicCubicLowerCriticalPoint (A : ℝ) :
    StrictConvexOn ℝ {B : ℝ | 0 ≤ A ^ 2 - 3 * B}
      (monicCubicLowerCriticalPoint A) := by
  constructor
  · rw [criticalCoefficientDomain_eq_Iic]
    exact convex_Iic _
  · intro B₁ hB₁ B₂ hB₂ hne a b ha hb hab
    have hδ : A ^ 2 - 3 * B₁ ≠ A ^ 2 - 3 * B₂ := by
      intro h
      apply hne
      linarith
    have hs := Real.strictConcaveOn_sqrt.2 hB₁ hB₂ hδ ha hb hab
    simp only [smul_eq_mul] at hs ⊢
    have harg : a * (A ^ 2 - 3 * B₁) + b * (A ^ 2 - 3 * B₂) =
        A ^ 2 - 3 * (a * B₁ + b * B₂) := by
      calc
        a * (A ^ 2 - 3 * B₁) + b * (A ^ 2 - 3 * B₂) =
            (a + b) * A ^ 2 - 3 * (a * B₁ + b * B₂) := by ring
        _ = A ^ 2 - 3 * (a * B₁ + b * B₂) := by rw [hab]; ring
    unfold monicCubicLowerCriticalPoint
    rw [← harg]
    have hA : a * A + b * A = A := by
      calc
        a * A + b * A = (a + b) * A := by ring
        _ = A := by rw [hab]; ring
    linarith

/-- The upper critical point is strictly concave in the linear coefficient on
the nonnegative critical-discriminant branch. -/
theorem strictConcaveOn_monicCubicUpperCriticalPoint (A : ℝ) :
    StrictConcaveOn ℝ {B : ℝ | 0 ≤ A ^ 2 - 3 * B}
      (monicCubicUpperCriticalPoint A) := by
  constructor
  · rw [criticalCoefficientDomain_eq_Iic]
    exact convex_Iic _
  · intro B₁ hB₁ B₂ hB₂ hne a b ha hb hab
    have hδ : A ^ 2 - 3 * B₁ ≠ A ^ 2 - 3 * B₂ := by
      intro h
      apply hne
      linarith
    have hs := Real.strictConcaveOn_sqrt.2 hB₁ hB₂ hδ ha hb hab
    simp only [smul_eq_mul] at hs ⊢
    have harg : a * (A ^ 2 - 3 * B₁) + b * (A ^ 2 - 3 * B₂) =
        A ^ 2 - 3 * (a * B₁ + b * B₂) := by
      calc
        a * (A ^ 2 - 3 * B₁) + b * (A ^ 2 - 3 * B₂) =
            (a + b) * A ^ 2 - 3 * (a * B₁ + b * B₂) := by ring
        _ = A ^ 2 - 3 * (a * B₁ + b * B₂) := by rw [hab]; ring
    unfold monicCubicUpperCriticalPoint
    rw [← harg]
    have hA : a * A + b * A = A := by
      calc
        a * A + b * A = (a + b) * A := by ring
        _ = A := by rw [hab]; ring
    linarith

/-- Non-strict convexity of the lower critical point in the linear coefficient. -/
theorem convexOn_monicCubicLowerCriticalPoint (A : ℝ) :
    ConvexOn ℝ {B : ℝ | 0 ≤ A ^ 2 - 3 * B}
      (monicCubicLowerCriticalPoint A) :=
  (strictConvexOn_monicCubicLowerCriticalPoint A).convexOn

/-- Non-strict concavity of the upper critical point in the linear coefficient. -/
theorem concaveOn_monicCubicUpperCriticalPoint (A : ℝ) :
    ConcaveOn ℝ {B : ℝ | 0 ≤ A ^ 2 - 3 * B}
      (monicCubicUpperCriticalPoint A) :=
  (strictConcaveOn_monicCubicUpperCriticalPoint A).concaveOn

/-- Explicit strict second-difference inequality for the lower critical point. -/
theorem monicCubicLowerCriticalPoint_midpoint_second_order_lt
    {A B₁ B₂ : ℝ} (hB₁ : 0 ≤ A ^ 2 - 3 * B₁) (hB₂ : 0 ≤ A ^ 2 - 3 * B₂)
    (hne : B₁ ≠ B₂) :
    2 * monicCubicLowerCriticalPoint A ((B₁ + B₂) / 2) <
      monicCubicLowerCriticalPoint A B₁ + monicCubicLowerCriticalPoint A B₂ := by
  rcases strictConvexOn_monicCubicLowerCriticalPoint A with ⟨-, hstrict⟩
  have h := hstrict hB₁ hB₂ hne
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num)
  simp only [smul_eq_mul] at h
  have harg : (1 / 2 : ℝ) * B₁ + (1 / 2 : ℝ) * B₂ = (B₁ + B₂) / 2 := by ring
  rw [harg] at h
  linarith

/-- Explicit strict second-difference inequality for the upper critical point. -/
theorem monicCubicUpperCriticalPoint_midpoint_second_order_lt
    {A B₁ B₂ : ℝ} (hB₁ : 0 ≤ A ^ 2 - 3 * B₁) (hB₂ : 0 ≤ A ^ 2 - 3 * B₂)
    (hne : B₁ ≠ B₂) :
    monicCubicUpperCriticalPoint A B₁ + monicCubicUpperCriticalPoint A B₂ <
      2 * monicCubicUpperCriticalPoint A ((B₁ + B₂) / 2) := by
  rcases strictConcaveOn_monicCubicUpperCriticalPoint A with ⟨-, hstrict⟩
  have h := hstrict hB₁ hB₂ hne
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num)
  simp only [smul_eq_mul] at h
  have harg : (1 / 2 : ℝ) * B₁ + (1 / 2 : ℝ) * B₂ = (B₁ + B₂) / 2 := by ring
  rw [harg] at h
  linarith

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicSecondOrderStatics

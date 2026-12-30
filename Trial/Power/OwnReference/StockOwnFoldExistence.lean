import Trial.Power.OwnReference.StockOwnFoldQuadratic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Explicit roots and existence criteria for own-reference middle folds

The discriminant detects zeros of the middle-regime derivative, but a fold also
requires the fixed-point equation and the strict middle-reference inequalities.
This file gives the two derivative roots explicitly and combines them with the
fixed-point predicate.  In particular, at the zero-discriminant strength
threshold a middle fold exists exactly when the vertex is a middle fixed point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open SafeAgents.StockChain.OwnFixedPoint.TotalBoundary
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- The smaller root of the middle-fold quadratic, when its discriminant is
nonnegative. -/
noncomputable def stockOwnFoldLowerRoot (γh ζ γr η β : ℝ) : ℝ :=
  ((β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) -
    Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β)) /
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)))

/-- The larger root of the middle-fold quadratic, when its discriminant is
nonnegative. -/
noncomputable def stockOwnFoldUpperRoot (γh ζ γr η β : ℝ) : ℝ :=
  ((β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) +
    Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β)) /
      (2 * (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η)))

/-- Explicit quadratic formula for the middle-fold derivative zeros. -/
lemma stockOwnFoldQuad_eq_zero_iff_eq_roots
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (hdisc : 0 ≤ stockOwnFoldDiscriminant γh ζ γr η β) (x : ℝ) :
    stockOwnFoldQuad γh ζ γr η β x = 0 ↔
      x = stockOwnFoldUpperRoot γh ζ γr η β ∨
        x = stockOwnFoldLowerRoot γh ζ γr η β := by
  have hsqrt : discrim
      (β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
      (-(β + Real.log 2) * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η))
      (Real.log 2 * stockUseLoss γh ζ γr η) =
      Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) *
        Real.sqrt (stockOwnFoldDiscriminant γh ζ γr η β) := by
    rw [Real.mul_self_sqrt hdisc]
    unfold discrim stockOwnFoldDiscriminant
    ring
  have h := quadratic_eq_zero_iff (K := ℝ) hA hsqrt x
  unfold stockOwnFoldUpperRoot stockOwnFoldLowerRoot
  convert h using 1 <;> (try unfold stockOwnFoldQuad) <;> ring

/-- A middle fold exists precisely when one of the two explicit derivative
roots is itself a middle fixed point.  Nonnegativity of the discriminant alone
is not sufficient: the fixed-point and strict middle-reference conditions are
part of this criterion. -/
lemma exists_stockOwnMiddleFold_iff_middleFixedPoint_roots
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hA : β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≠ 0)
    (hdisc : 0 ≤ stockOwnFoldDiscriminant γh ζ γr η β) :
    (∃ x, stockOwnMiddleFold γh ζ γr η β x) ↔
      stockOwnMiddleFixedPoint γh ζ γr η β (stockOwnFoldUpperRoot γh ζ γr η β) ∨
        stockOwnMiddleFixedPoint γh ζ γr η β (stockOwnFoldLowerRoot γh ζ γr η β) := by
  constructor
  · rintro ⟨x, hx⟩
    have hq := ((stockOwnMiddleFold_iff_quad hγh hγr hx.1.1).1 hx).2
    rcases (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc x).1 hq with rfl | rfl
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  · rintro (h | h)
    · refine ⟨stockOwnFoldUpperRoot γh ζ γr η β,
        (stockOwnMiddleFold_iff_quad hγh hγr h.1).2 ⟨h, ?_⟩⟩
      exact (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc _).2 (Or.inl rfl)
    · refine ⟨stockOwnFoldLowerRoot γh ζ γr η β,
        (stockOwnMiddleFold_iff_quad hγh hγr h.1).2 ⟨h, ?_⟩⟩
      exact (stockOwnFoldQuad_eq_zero_iff_eq_roots hA hdisc _).2 (Or.inr rfl)

/-- At the zero-discriminant strength threshold, a middle fold exists exactly
when the quadratic vertex is a middle fixed point. -/
lemma exists_stockOwnMiddleFold_iff_middleFixedPoint_vertex_of_eq_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β = stockOwnFoldStrengthThreshold γh ζ γr η) :
    (∃ x, stockOwnMiddleFold γh ζ γr η β x) ↔
      stockOwnMiddleFixedPoint γh ζ γr η β ((β + Real.log 2) / (2 * β)) := by
  constructor
  · rintro ⟨x, hx⟩
    have hq := ((stockOwnMiddleFold_iff_quad hγh.le hγr.le hx.1.1).1 hx).2
    have hxv := (stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold
      hγh hθ hγr hβ x).1 hq
    rw [← hxv]
    exact hx.1
  · intro h
    refine ⟨(β + Real.log 2) / (2 * β),
      (stockOwnMiddleFold_iff_quad hγh.le hγr.le h.1).2 ⟨h, ?_⟩⟩
    exact (stockOwnFoldQuad_eq_zero_iff_eq_vertex_of_eq_strengthThreshold
      hγh hθ hγr hβ _).2 rfl

/-- Below the explicit strength threshold there is no middle fold. -/
lemma not_exists_stockOwnMiddleFold_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    ¬ ∃ x, stockOwnMiddleFold γh ζ γr η β x := by
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge
    (stockOwnFoldStrengthThreshold_le_of_stockOwnMiddleFold hγh hθ hγr hx)) hβ

end SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation

import Trial.Power.OwnReference.StockOwnFoldExistence
import Trial.Power.OwnReference.StockOwnNoDiscount

/-!
# Singleton formulations of own-reference uniqueness

The fold-threshold uniqueness theorem is converted to statements about the set
`stockOwnFixedPoints`.  The bounds not requiring existence are separated from
the exact singleton/cardinality statements, which additionally assume `0 < ζ`.
The two degenerate regimes have explicit singleton fixed-point sets.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniqueCardinality

open Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.TotalCardinality

variable {γh ζ γr η β x y : ℝ}

/-- Below the fold-strength threshold, the fixed-point set is subsingleton.
No existence hypothesis (in particular, no positivity of `ζ`) is needed. -/
theorem subsingleton_stockOwnFixedPoints_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    (stockOwnFixedPoints γh ζ γr η β).Subsingleton := by
  intro x hx y hy
  exact stockOwnFixedPoint_eq_of_lt_strengthThreshold
    hγh hθ hγr hβ0 hβ hx hy

/-- Below the fold-strength threshold there is at most one fixed point, in
`encard` form and without an existence assumption. -/
theorem encard_stockOwnFixedPoints_le_one_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    (stockOwnFixedPoints γh ζ γr η β).encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.2
    (subsingleton_stockOwnFixedPoints_of_lt_strengthThreshold hγh hθ hγr hβ0 hβ)

/-- Natural-cardinality form of the at-most-one bound below the fold threshold. -/
theorem ncard_stockOwnFixedPoints_le_one_of_lt_strengthThreshold
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    (stockOwnFixedPoints γh ζ γr η β).ncard ≤ 1 := by
  apply (Set.ncard_le_one
    (finite_stockOwnFixedPoints hγh hθ hγr.le hβ0)).2
  exact subsingleton_stockOwnFixedPoints_of_lt_strengthThreshold hγh hθ hγr hβ0 hβ

/-- With the standard existence hypotheses, the fixed-point set below the fold
threshold is exactly a singleton. -/
theorem stockOwnFixedPoints_eq_singleton_of_lt_strengthThreshold
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    ∃ x : ℝ, stockOwnFixedPoints γh ζ γr η β = {x} := by
  obtain ⟨x, hx, hunique⟩ :=
    existsUnique_stockOwnFixedPoint_of_lt_strengthThreshold hγh hζ hθ hγr hβ0 hβ
  refine ⟨x, ?_⟩
  ext y
  simp only [stockOwnFixedPoints, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hy
    exact hunique y hy
  · rintro rfl
    exact hx

/-- Below the fold-strength threshold, the standard existence hypotheses give
`encard` exactly one. -/
theorem encard_stockOwnFixedPoints_eq_one_of_lt_strengthThreshold
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    (stockOwnFixedPoints γh ζ γr η β).encard = 1 :=
  Set.encard_eq_one.2
    (stockOwnFixedPoints_eq_singleton_of_lt_strengthThreshold hγh hζ hθ hγr hβ0 hβ)

/-- Natural-cardinality form of exact uniqueness below the fold threshold. -/
theorem ncard_stockOwnFixedPoints_eq_one_of_lt_strengthThreshold
    (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hβ0 : 0 ≤ β) (hβ : β < stockOwnFoldStrengthThreshold γh ζ γr η) :
    (stockOwnFixedPoints γh ζ γr η β).ncard = 1 :=
  Set.ncard_eq_one.2
    (stockOwnFixedPoints_eq_singleton_of_lt_strengthThreshold hγh hζ hθ hγr hβ0 hβ)

/-- At zero strength the fixed-point set is `{1/2}` for arbitrary parameters. -/
theorem stockOwnFixedPoints_zero_beta_eq_singleton (γh ζ γr η : ℝ) :
    stockOwnFixedPoints γh ζ γr η 0 = {1 / 2} := by
  ext x
  simp only [stockOwnFixedPoints, mem_ofPred_eq, mem_singleton_iff]
  exact stockOwnFixedPoint_zero_beta_iff γh ζ γr η x

/-- With no robot discounting, the fixed-point set is the explicit logistic
singleton for every real strength. -/
theorem stockOwnFixedPoints_zero_discount_eq_singleton
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (β : ℝ) :
    stockOwnFixedPoints γh ζ 0 η β =
      {stockLogistic (β * stockHoldAfter γh ζ 0 η)} := by
  ext x
  simp only [stockOwnFixedPoints, mem_ofPred_eq, mem_singleton_iff]
  exact stockOwnFixedPoint_zero_discount_iff hγh hθ

end SafeAgents.StockChain.OwnFixedPoint.UniqueCardinality

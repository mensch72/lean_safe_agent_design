import Trial.Power.OwnReference.ParAggregationCrossClassRegimes

/-!
# Global constant regimes under strict endpoint dominance

Strict endpoint dominance does not give a uniform strict order between the
two aggregation classes: either class can lie on either side of `1 / 2`.
It does, however, force one entire class into its constant-endpoint regime.
This file proves that global alternative for all totalised extrema and all
real strengths.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- Componentwise strict endpoint dominance forces at least one overseer to
have equal endpoint capabilities. -/
theorem firstCan_eq_or_secondCan_eq_of_endpoint_lt
    {f₀ f₁ s₀ s₁ : Bool}
    (h0 : f₀ ≤ s₀) (h1 : f₁ ≤ s₁)
    (hstrict : f₀ < s₀ ∨ f₁ < s₁) :
    f₀ = f₁ ∨ s₀ = s₁ := by
  cases f₀ <;> cases f₁ <;> cases s₀ <;> cases s₁ <;>
    simp_all [Bool.le_iff_imp, Bool.lt_iff]

/-- Equal general endpoint capabilities make both totalised general extrema
`1 / 2`, including the default negative-strength regime. -/
theorem generalExtremaTotal_eq_half_of_firstCan_eq
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : firstCan stop false = firstCan stop true) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  by_cases hb : 0 ≤ b
  · rw [generalLeastTotal_of_nonneg stop hb κ hε hε1,
      generalGreatestTotal_of_nonneg stop hb κ hε hε1]
    constructor
    · apply (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε _ h b).1
      exact generalLeast_fixedPoint stop hb κ hε hε1
    · apply (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε _ h b).1
      exact generalGreatest_fixedPoint stop hb κ hε hε1
  · have hbnonpos : b ≤ 0 := le_of_not_ge hb
    exact ⟨generalLeastTotal_eq_half_of_nonpos stop hbnonpos κ hε hε1,
      generalGreatestTotal_eq_half_of_nonpos stop hbnonpos κ hε hε1⟩

/-- Under strict endpoint dominance, at least one whole cross-class family of
totalised extrema is constant at `1 / 2`.  The first alternative contains the
general and minimum-dual extrema; the second contains the maximum-aggregation
and second-overseer extrema.  This holds at every real strength. -/
theorem generalDualOrAnySecondExtremaTotal_eq_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      dualLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      dualGreatestTotal stop b κ hε hε1 = 1 / 2) ∨
    (anyLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      anyGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      generalLeastTotal (secondStop stop) b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 / 2) := by
  rcases firstCan_eq_or_secondCan_eq_of_endpoint_lt h0 h1 hstrict with hf | hs
  · left
    rcases generalExtremaTotal_eq_half_of_firstCan_eq stop b κ hε hε1 hf with ⟨hGL, hGG⟩
    refine ⟨hGL, hGG, ?_, ?_⟩
    · rw [dualLeastTotal_eq_generalLeastTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hGL
    · rw [dualGreatestTotal_eq_generalGreatestTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hGG
  · right
    have hs' : firstCan (secondStop stop) false = firstCan (secondStop stop) true := by
      simpa only [firstCan_secondStop] using hs
    rcases generalExtremaTotal_eq_half_of_firstCan_eq (secondStop stop) b κ hε hε1 hs' with ⟨hSL, hSG⟩
    refine ⟨?_, ?_, hSL, hSG⟩
    · rw [anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hSL
    · rw [anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hSG

end SafeAgents.Constrained.SwitchOwn.Aggregations

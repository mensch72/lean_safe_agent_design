import Trial.Power.OwnReference.ParAggregationGlobalRegimes

/-!
# Strict `Par`-reference separation from the global constant regime

Under strict endpoint dominance, one whole cross-class family of totalised
extrema is constantly `1 / 2`.  Since every middle `Par` reference is strictly
below `1 / 2`, that family is strictly separated from the entire middle branch,
uniformly in the aggregation strength and the middle-branch parameter.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- The global constant-regime alternative gives a uniform strict separation
from every middle `Par` reference.  The first alternative separates the general
and minimum-dual extrema; the second separates the maximum-aggregation and
second-overseer extrema. -/
theorem midRef_lt_generalDualOrAnySecondExtremaTotal_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (∀ (b t : ℝ),
      midRef t < generalLeastTotal stop b κ hε hε1 ∧
        midRef t < generalGreatestTotal stop b κ hε hε1 ∧
        midRef t < dualLeastTotal stop b κ hε hε1 ∧
        midRef t < dualGreatestTotal stop b κ hε hε1) ∨
    (∀ (b t : ℝ),
      midRef t < anyLeastTotal stop b κ hε hε1 ∧
        midRef t < anyGreatestTotal stop b κ hε hε1 ∧
        midRef t < generalLeastTotal (secondStop stop) b κ hε hε1 ∧
        midRef t < generalGreatestTotal (secondStop stop) b κ hε hε1) := by
  rcases firstCan_eq_or_secondCan_eq_of_endpoint_lt h0 h1 hstrict with hf | hs
  · left
    intro b t
    rcases generalExtremaTotal_eq_half_of_firstCan_eq stop b κ hε hε1 hf with ⟨hGL, hGG⟩
    have hDL : dualLeastTotal stop b κ hε hε1 = 1 / 2 := by
      rw [dualLeastTotal_eq_generalLeastTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hGL
    have hDG : dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
      rw [dualGreatestTotal_eq_generalGreatestTotal_of_endpoint_le stop b κ hε hε1 h0 h1]
      exact hGG
    rw [hGL, hGG, hDL, hDG]
    exact ⟨midRef_lt_half t, midRef_lt_half t, midRef_lt_half t, midRef_lt_half t⟩
  · right
    intro b t
    have hs' : firstCan (secondStop stop) false = firstCan (secondStop stop) true := by
      simpa only [firstCan_secondStop] using hs
    rcases generalExtremaTotal_eq_half_of_firstCan_eq
      (secondStop stop) b κ hε hε1 hs' with ⟨hSL, hSG⟩
    have hAL : anyLeastTotal stop b κ hε hε1 = 1 / 2 := by
      rw [anyLeastTotal_eq_generalLeastTotal_secondStop_of_endpoint_le
        stop b κ hε hε1 h0 h1]
      exact hSL
    have hAG : anyGreatestTotal stop b κ hε hε1 = 1 / 2 := by
      rw [anyGreatestTotal_eq_generalGreatestTotal_secondStop_of_endpoint_le
        stop b κ hε hε1 h0 h1]
      exact hSG
    rw [hAL, hAG, hSL, hSG]
    exact ⟨midRef_lt_half t, midRef_lt_half t, midRef_lt_half t, midRef_lt_half t⟩

/-- At each fixed aggregation strength and middle-branch parameter, strict
endpoint dominance strictly separates at least one whole cross-class family
from the middle `Par` reference. -/
theorem midRef_lt_extremaTotal_at_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b t : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    (midRef t < generalLeastTotal stop b κ hε hε1 ∧
      midRef t < generalGreatestTotal stop b κ hε hε1 ∧
      midRef t < dualLeastTotal stop b κ hε hε1 ∧
      midRef t < dualGreatestTotal stop b κ hε hε1) ∨
    (midRef t < anyLeastTotal stop b κ hε hε1 ∧
      midRef t < anyGreatestTotal stop b κ hε hε1 ∧
      midRef t < generalLeastTotal (secondStop stop) b κ hε hε1 ∧
      midRef t < generalGreatestTotal (secondStop stop) b κ hε hε1) := by
  rcases midRef_lt_generalDualOrAnySecondExtremaTotal_of_endpoint_lt
    stop κ hε hε1 h0 h1 hstrict with h | h
  · exact Or.inl (h b t)
  · exact Or.inr (h b t)

end SafeAgents.Constrained.SwitchOwn.Aggregations

namespace SafeAgents.Constrained.ParOwnBranch

/-- The exact gap from a middle reference to the constant value `1 / 2` is the
middle reference at the opposite parameter. -/
theorem half_sub_midRef_eq_midRef_neg (t : ℝ) :
    1 / 2 - midRef t = midRef (-t) := by
  have h := midRef_add_midRef_neg t
  linarith

end SafeAgents.Constrained.ParOwnBranch

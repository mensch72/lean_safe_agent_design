import Trial.Power.OwnReference.ParCrossLawPositiveStrength
import Trial.Power.OwnReference.StrictAggregationDominance

/-!
# Strict separation of fixed-point fibres at the middle `Par` reference

Strict endpoint dominance separates the dominated and dominating overseers.
At the middle `Par` reference, which is strictly below `1/2`, this in fact makes
their positive-strength fixed-point fibres disjoint.  The proof is a finite
Boolean regime analysis: constant fibres meet only at `1/2`, the increasing
regime is obstructed by the existing exponent-gap sign theorem, and strict
dominance forces the second overseer into a constant fibre in the remaining
decreasing regime.  The existing aggregation collapses transport the result to
the maximum and minimum-dual equations.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- A second overseer with equal endpoint capabilities has only the fixed point
`1/2`, at every strength, floor and exponent. -/
theorem secondFixedPoint_iff_half_of_secondCan_eq
    (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ)
    (h : secondCan stop false = secondCan stop true) :
    SecondFixedPoint stop b κ ε x ↔ x = 1 / 2 := by
  rw [secondFixedPoint_iff_general]
  exact generalFixedPoint_iff_half_of_firstCan_eq (secondStop stop) κ ε x
    (by simpa only [firstCan_secondStop] using h) b

/-- At the middle `Par` reference, strict endpoint dominance makes the general
and second-overseer positive-strength fixed-point fibres disjoint. -/
theorem not_generalFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε (midRef t) ∧
      SecondFixedPoint stop b κ ε (midRef t)) := by
  rintro ⟨hg, hs⟩
  have hmid : midRef t < 1 / 2 := midRef_lt_half t
  cases hf0 : firstCan stop false <;> cases hf1 : firstCan stop true
  · have hh : midRef t = 1 / 2 :=
      (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε (midRef t)
        (hf0.trans hf1.symm) b).1 hg
    linarith
  · exact (not_generalFixedPoint_at_parMidPowerOnly_of_increasing
      stop t b κ hb hε hε1 hf0 hf1) hg
  · have hs0 : secondCan stop false = true := by
      cases h : secondCan stop false <;> simp_all [Bool.le_iff_imp]
    have hs1 : secondCan stop true = true := by
      rcases hstrict with hlt0 | hlt1
      · simp [hf0, Bool.lt_iff] at hlt0
      · cases h : secondCan stop true <;> simp_all [Bool.lt_iff]
    have hh : midRef t = 1 / 2 :=
      (secondFixedPoint_iff_half_of_secondCan_eq stop b κ ε (midRef t)
        (hs0.trans hs1.symm)).1 hs
    linarith
  · have hh : midRef t = 1 / 2 :=
      (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε (midRef t)
        (hf0.trans hf1.symm) b).1 hg
    linarith

/-- Strict endpoint dominance also separates the general and maximum-
aggregation fixed-point fibres at the middle `Par` reference. -/
theorem not_generalFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε (midRef t) ∧
      AnyFixedPoint stop b κ ε (midRef t)) := by
  rintro ⟨hg, ha⟩
  apply not_generalFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict
  exact ⟨hg, (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le
    h0 h1 b κ ε (midRef t)).1 ha⟩

/-- Strict endpoint dominance separates the minimum-dual and second-overseer
fixed-point fibres at the middle `Par` reference. -/
theorem not_dualFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε (midRef t) ∧
      SecondFixedPoint stop b κ ε (midRef t)) := by
  rintro ⟨hd, hs⟩
  apply not_generalFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε (midRef t)).1 hd, hs⟩

/-- The dominated minimum-dual and dominating maximum-aggregation fixed-point
fibres are disjoint at the middle `Par` reference under strict endpoint
dominance. -/
theorem not_dualFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε (midRef t) ∧
      AnyFixedPoint stop b κ ε (midRef t)) := by
  rintro ⟨hd, ha⟩
  apply not_generalFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε (midRef t)).1 hd, ha⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

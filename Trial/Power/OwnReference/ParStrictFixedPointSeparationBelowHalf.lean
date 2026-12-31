import Trial.Power.OwnReference.ParStrictFixedPointSeparation

/-!
# Strict aggregation separation at every point below one half

The merged `Par` separation theorems are stated at `midRef t`.  The same
Boolean-regime argument applies at an arbitrary `x < 1 / 2`: a fixed point
itself supplies the unit-interval bounds needed for the increasing-regime gap
estimate.  This file proves that general form and transports it across the
endpoint-dominance collapses.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological
open Set

/-- In the increasing orientation, no positive-strength general fixed point
lies strictly below `1 / 2`.  The unit-interval hypothesis is obtained from
the proposed fixed point itself. -/
theorem not_generalFixedPoint_of_lt_half_of_increasing
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true) :
    ¬ GeneralFixedPoint stop b κ ε x := by
  intro hfix
  have hpos := delta_pos_of_fixedPoint_of_lt_half hb hx hfix
  have hbounds := SwitchOwnTopological.fixedPoint_bounds hfix
  have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hbounds.1.le, hbounds.2.le⟩
  have hnonpos := general_delta_nonpos_of_increasing stop κ hε hε1 h0 h1 hxunit
  linarith

/-- Strict endpoint dominance separates the general and second-overseer
fixed-point fibres at every point strictly below `1 / 2`. -/
theorem not_generalFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε x ∧ SecondFixedPoint stop b κ ε x) := by
  rintro ⟨hg, hs⟩
  cases hf0 : firstCan stop false <;> cases hf1 : firstCan stop true
  · have hh : x = 1 / 2 :=
      (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε x
        (hf0.trans hf1.symm) b).1 hg
    linarith
  · exact (not_generalFixedPoint_of_lt_half_of_increasing
      stop b x κ hb hε hε1 hx hf0 hf1) hg
  · have hs0 : secondCan stop false = true := by
      cases h : secondCan stop false <;> simp_all [Bool.le_iff_imp]
    have hs1 : secondCan stop true = true := by
      rcases hstrict with hlt0 | hlt1
      · simp [hf0, Bool.lt_iff] at hlt0
      · cases h : secondCan stop true <;> simp_all [Bool.lt_iff]
    have hh : x = 1 / 2 :=
      (secondFixedPoint_iff_half_of_secondCan_eq stop b κ ε x
        (hs0.trans hs1.symm)).1 hs
    linarith
  · have hh : x = 1 / 2 :=
      (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε x
        (hf0.trans hf1.symm) b).1 hg
    linarith

/-- Strict endpoint dominance also separates the general and
maximum-aggregation fixed-point fibres below `1 / 2`. -/
theorem not_generalFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rintro ⟨hg, ha⟩
  apply not_generalFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨hg, (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le
    h0 h1 b κ ε x).1 ha⟩

/-- Strict endpoint dominance separates the minimum-dual and second-overseer
fixed-point fibres below `1 / 2`. -/
theorem not_dualFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε x ∧ SecondFixedPoint stop b κ ε x) := by
  rintro ⟨hd, hs⟩
  apply not_generalFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε x).1 hd, hs⟩

/-- The dominated minimum-dual and dominating maximum-aggregation fixed-point
fibres are disjoint at every point strictly below `1 / 2`. -/
theorem not_dualFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rintro ⟨hd, ha⟩
  apply not_generalFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε x).1 hd, ha⟩

/-- The two endpoint-dominance collapse classes cannot both have a fixed point
at the same point strictly below `1 / 2`. -/
theorem not_generalOrDual_and_secondOrAny_of_lt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x < 1 / 2)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((GeneralFixedPoint stop b κ ε x ∨ DualFixedPoint stop b κ ε x) ∧
      (SecondFixedPoint stop b κ ε x ∨ AnyFixedPoint stop b κ ε x)) := by
  rintro ⟨hg | hg, hs | hs⟩
  · exact not_generalFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_generalFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_secondFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_anyFixedPoint_of_lt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

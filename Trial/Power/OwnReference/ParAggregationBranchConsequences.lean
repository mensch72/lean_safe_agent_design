import Trial.Power.OwnReference.ParStrictFixedPointSeparation
import Trial.Power.OwnReference.ParBranchOrderRefinements

/-!
# Fixed-point localization and strict extrema for the explicit `Par` branches

Every scalar own-reference fixed point lies strictly between zero and one.
Consequently none of the four outer explicit `Par` references can belong to a
fixed-point fibre: a fixed point at any of the five explicit references must be
the middle reference.  At that middle reference, strict endpoint dominance also
separates the least/greatest fixed points of the dominated and dominating
aggregation laws, not just their fixed-point predicates.
-/

namespace SafeAgents.SwitchOwnTopological

open SafeAgents.Constrained.ParOwnBranch

/-- No scalar own-reference fixed point occurs at an unpenalised high reference. -/
theorem not_scalarFixedPoint_at_highRef {b A₀ A₁ a : ℝ} {M : ℝ → ℝ}
    (h : FixedPoint b A₀ A₁ M (highRef a)) : False := by
  have hb := fixedPoint_bounds h
  linarith [one_lt_highRef a]

/-- No scalar own-reference fixed point occurs at an unpenalised low reference. -/
theorem not_scalarFixedPoint_at_lowRef {b A₀ A₁ a : ℝ} {M : ℝ → ℝ}
    (h : FixedPoint b A₀ A₁ M (lowRef a)) : False := by
  have hb := fixedPoint_bounds h
  linarith [lowRef_lt_neg_half a]

/-- No scalar own-reference fixed point occurs at a penalised high reference. -/
theorem not_scalarFixedPoint_at_penaltyHighRef {b A₀ A₁ a : ℝ} {M : ℝ → ℝ}
    (h : FixedPoint b A₀ A₁ M (penaltyHighRef a)) : False := by
  have hb := fixedPoint_bounds h
  linarith [one_lt_penaltyHighRef a]

/-- No scalar own-reference fixed point occurs at a penalised low reference. -/
theorem not_scalarFixedPoint_at_penaltyLowRef {b A₀ A₁ a : ℝ} {M : ℝ → ℝ}
    (h : FixedPoint b A₀ A₁ M (penaltyLowRef a)) : False := by
  have hb := fixedPoint_bounds h
  linarith [penaltyLowRef_lt_neg_half a]

/-- A scalar fixed point at any of the five explicit `Par` references localizes
to the middle reference; all four outer alternatives are impossible. -/
theorem eq_midRef_of_fixedPoint_of_explicitParRef
    {b A₀ A₁ r a c t d e : ℝ} {M : ℝ → ℝ}
    (hfix : FixedPoint b A₀ A₁ M r)
    (hr : r = highRef a ∨ r = lowRef c ∨ r = midRef t ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    r = midRef t := by
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact (not_scalarFixedPoint_at_highRef hfix).elim
  · exact (not_scalarFixedPoint_at_lowRef hfix).elim
  · rfl
  · exact (not_scalarFixedPoint_at_penaltyHighRef hfix).elim
  · exact (not_scalarFixedPoint_at_penaltyLowRef hfix).elim

end SafeAgents.SwitchOwnTopological

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- All four scalar aggregation fixed-point laws obey the same explicit-branch
localization: only the middle `Par` reference can lie in their fibres. -/
theorem explicitParRef_fixedPoint_localization
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} {κ : ℕ}
    {ε r a c t d e : ℝ}
    (hr : r = highRef a ∨ r = lowRef c ∨ r = midRef t ∨
      r = penaltyHighRef d ∨ r = penaltyLowRef e) :
    (GeneralFixedPoint stop b κ ε r → r = midRef t) ∧
      (SecondFixedPoint stop b κ ε r → r = midRef t) ∧
      (AnyFixedPoint stop b κ ε r → r = midRef t) ∧
      (DualFixedPoint stop b κ ε r → r = midRef t) := by
  exact ⟨fun h => eq_midRef_of_fixedPoint_of_explicitParRef h hr,
    fun h => eq_midRef_of_fixedPoint_of_explicitParRef h hr,
    fun h => eq_midRef_of_fixedPoint_of_explicitParRef h hr,
    fun h => eq_midRef_of_fixedPoint_of_explicitParRef h hr⟩

/-- Strict endpoint dominance separates the two endpoint-dominance collapse
classes at the middle reference: the general/minimum-dual class and the
second-overseer/maximum-aggregation class cannot both have a fixed point there. -/
theorem not_generalOrDual_and_secondOrAny_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((GeneralFixedPoint stop b κ ε (midRef t) ∨
        DualFixedPoint stop b κ ε (midRef t)) ∧
      (SecondFixedPoint stop b κ ε (midRef t) ∨
        AnyFixedPoint stop b κ ε (midRef t))) := by
  rintro ⟨hg | hg, hs | hs⟩
  · exact not_generalFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict ⟨hg, hs⟩
  · exact not_generalFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict ⟨hg, hs⟩

private theorem not_extrema_eq_of_separated
    {P Q : ℝ → Prop} {L G L' G' x : ℝ}
    (hL : P L) (hG : P G) (hL' : Q L') (hG' : Q G')
    (hsep : ¬ (P x ∧ Q x)) :
    ¬ ((L = x ∨ G = x) ∧ (L' = x ∨ G' = x)) := by
  rintro ⟨hp, hq⟩
  apply hsep
  constructor
  · rcases hp with h | h
    · rw [← h]
      exact hL
    · rw [← h]
      exact hG
  · rcases hq with h | h
    · rw [← h]
      exact hL'
    · rw [← h]
      exact hG'

/-- Strict endpoint dominance prevents a general extremum and a
maximum-aggregation extremum from both equal the middle reference. -/
theorem not_generalExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeast stop hb.le κ hε hε1 = midRef t ∨
        generalGreatest stop hb.le κ hε hε1 = midRef t) ∧
      (anyLeast stop hb.le κ hε hε1 = midRef t ∨
        anyGreatest stop hb.le κ hε hε1 = midRef t)) := by
  exact not_extrema_eq_of_separated
    (generalLeast_fixedPoint stop hb.le κ hε hε1)
    (generalGreatest_fixedPoint stop hb.le κ hε hε1)
    (anyLeast_fixedPoint stop hb.le κ hε hε1)
    (anyGreatest_fixedPoint stop hb.le κ hε hε1)
    (not_generalFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict)

/-- Strict endpoint dominance prevents a minimum-dual extremum and a
maximum-aggregation extremum from both equal the middle reference. -/
theorem not_dualExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeast stop hb.le κ hε hε1 = midRef t ∨
        dualGreatest stop hb.le κ hε hε1 = midRef t) ∧
      (anyLeast stop hb.le κ hε hε1 = midRef t ∨
        anyGreatest stop hb.le κ hε hε1 = midRef t)) := by
  exact not_extrema_eq_of_separated
    (dualLeast_fixedPoint stop hb.le κ hε hε1)
    (dualGreatest_fixedPoint stop hb.le κ hε hε1)
    (anyLeast_fixedPoint stop hb.le κ hε hε1)
    (anyGreatest_fixedPoint stop hb.le κ hε hε1)
    (not_dualFixedPoint_and_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
      stop t b κ hb hε hε1 h0 h1 hstrict)

/-- The general/second-overseer extremum separation follows from the
maximum-aggregation version and the exact endpoint-dominance collapse. -/
theorem not_generalExtremum_and_secondExtremum_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((generalLeast stop hb.le κ hε hε1 = midRef t ∨
        generalGreatest stop hb.le κ hε hε1 = midRef t) ∧
      (generalLeast (secondStop stop) hb.le κ hε hε1 = midRef t ∨
        generalGreatest (secondStop stop) hb.le κ hε hε1 = midRef t)) := by
  rw [← anyLeast_eq_generalLeast_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1,
    ← anyGreatest_eq_generalGreatest_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1]
  exact not_generalExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

/-- The minimum-dual/second-overseer extremum separation likewise follows by
collapsing the second overseer's auxiliary extrema to the maximum aggregation. -/
theorem not_dualExtremum_and_secondExtremum_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((dualLeast stop hb.le κ hε hε1 = midRef t ∨
        dualGreatest stop hb.le κ hε hε1 = midRef t) ∧
      (generalLeast (secondStop stop) hb.le κ hε hε1 = midRef t ∨
        generalGreatest (secondStop stop) hb.le κ hε hε1 = midRef t)) := by
  rw [← anyLeast_eq_generalLeast_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1,
    ← anyGreatest_eq_generalGreatest_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1]
  exact not_dualExtremum_and_anyExtremum_at_parMidPowerOnly_of_endpoint_lt
    stop t hb κ hε hε1 h0 h1 hstrict

end SafeAgents.Constrained.SwitchOwn.Aggregations

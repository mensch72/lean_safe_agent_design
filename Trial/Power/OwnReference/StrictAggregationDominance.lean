import Trial.Power.OwnReference.ParPenaltyPowerComparison

/-!
# Strict separation and uniqueness for dominated aggregations

Endpoint dominance collapses the maximum and minimum aggregations to the
second and first overseer, respectively.  Strict endpoint dominance additionally
separates their capabilities throughout the open unit interval.  Away from the
measure floor, and for a positive exponent, this gives strict separation of the
own-reference measures.  The exact fixed-point collapses also transport
uniqueness in both directions.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open SafeAgents.Constrained.ParOwnBranch
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- On the open unit interval, componentwise endpoint dominance gives a strict
capability gap exactly when at least one endpoint inequality is strict. -/
theorem capability_lt_secondCapability_iff_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    capability stop x < secondCapability stop x ↔
      firstCan stop false < secondCan stop false ∨
        firstCan stop true < secondCan stop true := by
  cases hf0 : firstCan stop false <;> cases hs0 : secondCan stop false <;>
    cases hf1 : firstCan stop true <;> cases hs1 : secondCan stop true <;>
    simp_all [capability, secondCapability, affineCapability, won, Bool.lt_iff,
      Bool.le_iff_imp]

/-- A larger capability has a strictly smaller scalar measure when the smaller
capability is above the floor and the exponent is nonzero. -/
theorem scalarMeasure_lt_of_capability_lt {C D : ℝ → ℝ} {κ : ℕ} {ε x : ℝ}
    (hε : 0 < ε) (hκ : κ ≠ 0) (hC : ε ≤ C x) (hCD : C x < D x) :
    scalarMeasure D κ ε x < scalarMeasure C κ ε x := by
  have hCpos : 0 < C x := hε.trans_le hC
  have hDpos : 0 < D x := hCpos.trans hCD
  unfold scalarMeasure
  rw [max_eq_right hC, max_eq_right (hC.trans hCD.le)]
  have hinv : (D x)⁻¹ < (C x)⁻¹ := inv_strictAnti₀ hCpos hCD
  have hpow : (D x)⁻¹ ^ κ < (C x)⁻¹ ^ κ :=
    pow_lt_pow_left₀ hinv (inv_nonneg.2 hDpos.le) hκ
  linarith

/-- Under endpoint dominance, the minimum and maximum capabilities are strictly
separated on the open unit interval exactly when an endpoint inequality is
strict. -/
theorem dualCapability_lt_anyCapability_iff_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dualCapability stop x < anyCapability stop x ↔
      firstCan stop false < secondCan stop false ∨
        firstCan stop true < secondCan stop true := by
  have hxc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  rw [dualCapability_eq_capability_of_endpoint_le h0 h1 hxc,
    anyCapability_eq_secondCapability_of_endpoint_le h0 h1 hxc]
  exact capability_lt_secondCapability_iff_of_endpoint_le h0 h1 hx

/-- Strict endpoint dominance strictly orders the two individual measures away
from the floor. -/
theorem secondMeasure_lt_measure_of_endpoint_lt
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (κ : ℕ) (hκ : κ ≠ 0) {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hfloor : ε ≤ capability stop x) :
    secondMeasure stop κ ε x < measure stop κ ε x := by
  change scalarMeasure (secondCapability stop) κ ε x <
    scalarMeasure (capability stop) κ ε x
  exact scalarMeasure_lt_of_capability_lt hε hκ hfloor
    ((capability_lt_secondCapability_iff_of_endpoint_le h0 h1 hx).2 hstrict)

/-- Strict endpoint dominance strictly orders the maximum and minimum
aggregation measures away from the floor. -/
theorem anyMeasure_lt_dualMeasure_of_endpoint_lt
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (κ : ℕ) (hκ : κ ≠ 0) {ε x : ℝ} (hε : 0 < ε)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hfloor : ε ≤ capability stop x) :
    anyMeasure stop κ ε x < dualMeasure stop κ ε x := by
  have hxc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  rw [anyMeasure_eq_secondMeasure_of_endpoint_le h0 h1 κ hxc ε,
    dualMeasure_eq_measure_of_endpoint_le h0 h1 κ hxc ε]
  exact secondMeasure_lt_measure_of_endpoint_lt h0 h1 hstrict κ hκ hε hx hfloor

/-- Endpoint dominance transports uniqueness between the maximum aggregation
and the second overseer, in both directions. -/
theorem existsUnique_anyFixedPoint_iff_existsUnique_secondFixedPoint_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (b : ℝ) (κ : ℕ) (ε : ℝ) :
    (∃! x, AnyFixedPoint stop b κ ε x) ↔
      ∃! x, SecondFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε x).1 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε y).2 hy
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε x).2 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε y).1 hy

/-- Endpoint dominance transports uniqueness between the minimum dual and the
first overseer, in both directions. -/
theorem existsUnique_dualFixedPoint_iff_existsUnique_general_of_endpoint_le
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) (b : ℝ) (κ : ℕ) (ε : ℝ) :
    (∃! x, DualFixedPoint stop b κ ε x) ↔
      ∃! x, GeneralFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε x).1 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε y).2 hy
  · rintro ⟨x, hx, hunique⟩
    refine ⟨x, (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε x).2 hx, ?_⟩
    intro y hy
    apply hunique y
    exact (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε y).1 hy

/-- For nonnegative strength, the maximum aggregation has a unique fixed point
exactly when its least and greatest fixed points coincide. -/
theorem existsUnique_anyFixedPoint_iff_anyLeast_eq_anyGreatest
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃! x, AnyFixedPoint stop b κ ε x) ↔
      anyLeast stop hb κ hε hε1 = anyGreatest stop hb κ hε hε1 := by
  constructor
  · rintro ⟨x, hx, hunique⟩
    have hL : anyLeast stop hb κ hε hε1 = x :=
      hunique _ (anyLeast_fixedPoint stop hb κ hε hε1)
    have hG : anyGreatest stop hb κ hε hε1 = x :=
      hunique _ (anyGreatest_fixedPoint stop hb κ hε hε1)
    exact hL.trans hG.symm
  · intro heq
    refine ⟨anyLeast stop hb κ hε hε1, anyLeast_fixedPoint stop hb κ hε hε1, ?_⟩
    intro y hy
    apply le_antisymm
    · rw [heq]
      exact le_anyGreatest_of_fixedPoint stop hb κ hε hε1 hy
    · exact anyLeast_le_of_fixedPoint stop hb κ hε hε1 hy

/-- For nonnegative strength, the minimum dual has a unique fixed point exactly
when its least and greatest fixed points coincide. -/
theorem existsUnique_dualFixedPoint_iff_dualLeast_eq_dualGreatest
    (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃! x, DualFixedPoint stop b κ ε x) ↔
      dualLeast stop hb κ hε hε1 = dualGreatest stop hb κ hε hε1 := by
  constructor
  · rintro ⟨x, hx, hunique⟩
    have hL : dualLeast stop hb κ hε hε1 = x :=
      hunique _ (dualLeast_fixedPoint stop hb κ hε hε1)
    have hG : dualGreatest stop hb κ hε hε1 = x :=
      hunique _ (dualGreatest_fixedPoint stop hb κ hε hε1)
    exact hL.trans hG.symm
  · intro heq
    refine ⟨dualLeast stop hb κ hε hε1, dualLeast_fixedPoint stop hb κ hε hε1, ?_⟩
    intro y hy
    apply le_antisymm
    · rw [heq]
      exact le_dualGreatest_of_fixedPoint stop hb κ hε hε1 hy
    · exact dualLeast_le_of_fixedPoint stop hb κ hε hε1 hy

/-! ### Strict cross-law bounds at the middle `Par` pure-power reference -/

private theorem parMidRef_mem_Ioo (t : ℝ) : midRef t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact midRef_pos t
  · linarith [midRef_lt_half t]

/-- At the middle `Par` reference, strict endpoint dominance is exactly the
strict separation of the minimum and maximum aggregation capabilities. -/
theorem dualCapability_lt_anyCapability_at_parMidPowerOnly_iff
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true) :
    dualCapability stop (midRef t) < anyCapability stop (midRef t) ↔
      firstCan stop false < secondCan stop false ∨
        firstCan stop true < secondCan stop true :=
  dualCapability_lt_anyCapability_iff_of_endpoint_le h0 h1 (parMidRef_mem_Ioo t)

/-- Strict endpoint dominance upgrades the merged non-strict second-overseer
measure bound at the middle `Par` reference, away from the floor. -/
theorem secondMeasure_lt_measure_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (κ : ℕ) (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfloor : ε ≤ capability stop (midRef t)) :
    secondMeasure stop κ ε (midRef t) < measure stop κ ε (midRef t) :=
  secondMeasure_lt_measure_of_endpoint_lt h0 h1 hstrict κ hκ hε
    (parMidRef_mem_Ioo t) hfloor

/-- Strict endpoint dominance separates the maximum and minimum aggregation
measures at the middle `Par` reference, away from the floor. -/
theorem anyMeasure_lt_dualMeasure_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (κ : ℕ) (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfloor : ε ≤ capability stop (midRef t)) :
    anyMeasure stop κ ε (midRef t) < dualMeasure stop κ ε (midRef t) :=
  anyMeasure_lt_dualMeasure_of_endpoint_lt h0 h1 hstrict κ hκ hε
    (parMidRef_mem_Ioo t) hfloor

/-- Strict endpoint dominance upgrades the merged cross-law measure bound at
the middle `Par` pure-power reference to a strict inequality. -/
theorem anyMeasure_lt_measure_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (κ : ℕ) (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfloor : ε ≤ capability stop (midRef t)) :
    anyMeasure stop κ ε (midRef t) < measure stop κ ε (midRef t) := by
  rw [← dualMeasure_eq_measure_at_parMidPowerOnly stop t h0 h1 κ (ε := ε)]
  exact anyMeasure_lt_dualMeasure_at_parMidPowerOnly_of_endpoint_lt
    stop t h0 h1 hstrict κ hκ hε hfloor

end SafeAgents.Constrained.SwitchOwn.Aggregations

import Trial.Power.OwnReference.ParPenaltyPowerComparison
import Trial.Power.OwnReference.DualAggregationBranches

/-!
# Positive-strength cross-law consequences at the middle Par power branch

The middle Par reference is always strictly below `1/2`.  At positive switch
strength, the logarithmic form of a scalar fixed point therefore forces its
exponent gap to be positive.  This file records that sign for the general,
second-overseer, maximum and dual equations, transports it across the
endpoint-dominance collapses, and derives extremal brackets and
increasing-orientation obstructions at the Par reference.
-/

namespace SafeAgents.SwitchOwnTopological

/-- At positive strength, a fixed point strictly below `1/2` has a strictly
positive exponent gap.  This is the sign form of the logarithmic fixed-point
equation; no continuity or monotonicity assumption on `M` is needed. -/
theorem delta_pos_of_fixedPoint_of_lt_half {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hb : 0 < b) (hx : x < 1 / 2) (h : FixedPoint b A₀ A₁ M x) :
    0 < delta A₀ A₁ M x := by
  have hx0 : 0 < x := (fixedPoint_bounds h).1
  have hlog : b * delta A₀ A₁ M x = Real.log ((1 - x) / x) :=
    (fixedPoint_iff_log.mp h).2.2
  have hratio : 1 < (1 - x) / x := by
    rw [lt_div_iff₀ hx0]
    linarith
  have hprod : 0 < b * delta A₀ A₁ M x := by
    rw [hlog]
    exact Real.log_pos hratio
  by_contra hδ
  have hδ' : delta A₀ A₁ M x ≤ 0 := le_of_not_gt hδ
  have hnonpos : b * delta A₀ A₁ M x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb.le hδ'
  linarith

end SafeAgents.SwitchOwnTopological

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open Set
open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- The middle Par power reference belongs to the closed unit interval. -/
theorem parMidPowerOnly_mem_Icc (t : ℝ) : midRef t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (midRef_pos t).le
  · linarith [midRef_lt_half t]

/-- At positive strength, a general fixed point at the middle Par power
reference has positive exponent gap. -/
theorem general_delta_pos_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (hb : 0 < b) (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) (midRef t) := by
  exact delta_pos_of_fixedPoint_of_lt_half hb (midRef_lt_half t) hfix

/-- At positive strength, a second-overseer fixed point at the middle Par power
reference has positive exponent gap. -/
theorem second_delta_pos_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (hb : 0 < b) (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (secondCan stop false)) (gap κ ε (secondCan stop true))
      (secondMeasure stop κ ε) (midRef t) := by
  exact delta_pos_of_fixedPoint_of_lt_half hb (midRef_lt_half t) hfix

/-- At positive strength, a maximum-aggregation fixed point at the middle Par
power reference has positive exponent gap. -/
theorem any_delta_pos_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (hb : 0 < b) (hfix : AnyFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) (midRef t) := by
  exact delta_pos_of_fixedPoint_of_lt_half hb (midRef_lt_half t) hfix

/-- At positive strength, a dual fixed point at the middle Par power reference
has positive exponent gap. -/
theorem dual_delta_pos_at_parMidPowerOnly
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (hb : 0 < b) (hfix : DualFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) (midRef t) := by
  exact delta_pos_of_fixedPoint_of_lt_half hb (midRef_lt_half t) hfix

/-- Endpoint dominance transports the positive-gap conclusion from the first
overseer's general equation to the minimum-dual equation at the Par reference. -/
theorem dual_delta_pos_at_parMidPowerOnly_of_generalFixedPoint
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hb : 0 < b) (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) (midRef t) := by
  apply dual_delta_pos_at_parMidPowerOnly stop t b κ ε hb
  exact (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε (midRef t)).2 hfix

/-- Endpoint dominance transports the positive-gap conclusion from the second
overseer's equation to the maximum aggregation at the Par reference. -/
theorem any_delta_pos_at_parMidPowerOnly_of_secondFixedPoint
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) (ε : ℝ)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hb : 0 < b) (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    0 < delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) (midRef t) := by
  apply any_delta_pos_at_parMidPowerOnly stop t b κ ε hb
  exact (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε (midRef t)).2 hfix

/-- A general fixed point at the middle Par power reference is bracketed by
the least and greatest dual fixed points under endpoint dominance. -/
theorem parMidPowerOnly_dual_bracket_of_generalFixedPoint
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    dualLeast stop hb.le κ hε hε1 ≤ midRef t ∧
      midRef t ≤ dualGreatest stop hb.le κ hε hε1 := by
  have hd : DualFixedPoint stop b κ ε (midRef t) :=
    (dualFixedPoint_iff_general_of_endpoint_le h0 h1 b κ ε (midRef t)).2 hfix
  exact ⟨dualLeast_le_of_fixedPoint stop hb.le κ hε hε1 hd,
    le_dualGreatest_of_fixedPoint stop hb.le κ hε hε1 hd⟩

/-- A second-overseer fixed point at the middle Par power reference is
bracketed by the least and greatest maximum-aggregation fixed points under
endpoint dominance. -/
theorem parMidPowerOnly_any_bracket_of_secondFixedPoint
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    anyLeast stop hb.le κ hε hε1 ≤ midRef t ∧
      midRef t ≤ anyGreatest stop hb.le κ hε hε1 := by
  have ha : AnyFixedPoint stop b κ ε (midRef t) :=
    (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le h0 h1 b κ ε (midRef t)).2 hfix
  exact ⟨anyLeast_le_of_fixedPoint stop hb.le κ hε hε1 ha,
    le_anyGreatest_of_fixedPoint stop hb.le κ hε hε1 ha⟩

/-- In the increasing general orientation, no positive-strength fixed point can
occur at the middle Par power reference: its exponent gap would be both
positive and nonpositive. -/
theorem not_generalFixedPoint_at_parMidPowerOnly_of_increasing
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true) :
    ¬ GeneralFixedPoint stop b κ ε (midRef t) := by
  intro hfix
  have hpos := general_delta_pos_at_parMidPowerOnly stop t b κ ε hb hfix
  have hnonpos := general_delta_nonpos_of_increasing stop κ hε hε1 h0 h1
    (parMidPowerOnly_mem_Icc t)
  linarith

/-- In the increasing maximum-aggregation orientation, the middle Par power
reference cannot be a positive-strength fixed point. -/
theorem not_anyFixedPoint_at_parMidPowerOnly_of_false_true
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    ¬ AnyFixedPoint stop b κ ε (midRef t) := by
  intro hfix
  have hh := half_le_of_anyFixedPoint_of_false_true h0 h1 hb.le κ hε hε1 hfix
  linarith [midRef_lt_half t]

/-- In the increasing dual orientation, the middle Par power reference cannot
be a positive-strength fixed point. -/
theorem not_dualFixedPoint_at_parMidPowerOnly_of_false_true
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    ¬ DualFixedPoint stop b κ ε (midRef t) := by
  intro hfix
  have hh := half_le_of_dualFixedPoint_of_false_true h0 h1 hb.le κ hε hε1 hfix
  linarith [midRef_lt_half t]

end SafeAgents.Constrained.SwitchOwn.Aggregations

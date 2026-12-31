import Trial.Power.OwnReference.ParStrictFixedPointSeparationBelowHalf

/-!
# Strict aggregation separation at every point above one half

This is the reflected companion to
`ParStrictFixedPointSeparationBelowHalf`.  Above `1 / 2`, the logarithmic
fixed-point equation gives a strictly negative exponent gap at positive
strength.  This obstructs the decreasing general regime; in the increasing
regime, strict endpoint dominance forces the second overseer into a constant
regime, whose only fixed point is `1 / 2`.
-/

namespace SafeAgents.SwitchOwnTopological

/-- At positive strength, a fixed point strictly above `1 / 2` has a strictly
negative exponent gap.  No continuity or monotonicity assumption on `M` is
needed. -/
theorem delta_neg_of_fixedPoint_of_gt_half {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hb : 0 < b) (hx : 1 / 2 < x) (h : FixedPoint b A₀ A₁ M x) :
    delta A₀ A₁ M x < 0 := by
  have hx0 : 0 < x := (fixedPoint_bounds h).1
  have hx1 : x < 1 := (fixedPoint_bounds h).2
  have hlog : b * delta A₀ A₁ M x = Real.log ((1 - x) / x) :=
    (fixedPoint_iff_log.mp h).2.2
  have hratio0 : 0 < (1 - x) / x := div_pos (by linarith) hx0
  have hratio1 : (1 - x) / x < 1 := by
    rw [div_lt_one hx0]
    linarith
  have hprod : b * delta A₀ A₁ M x < 0 := by
    rw [hlog]
    exact Real.log_neg hratio0 hratio1
  by_contra hδ
  have hδnonneg : 0 ≤ delta A₀ A₁ M x := le_of_not_gt hδ
  have hnonneg : 0 ≤ b * delta A₀ A₁ M x := mul_nonneg hb.le hδnonneg
  linarith

end SafeAgents.SwitchOwnTopological

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological
open Set

/-- In the decreasing orientation, no positive-strength general fixed point
lies strictly above `1 / 2`.  The unit-interval hypothesis is obtained from
the proposed fixed point itself. -/
theorem not_generalFixedPoint_of_gt_half_of_decreasing
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false) :
    ¬ GeneralFixedPoint stop b κ ε x := by
  intro hfix
  have hneg := delta_neg_of_fixedPoint_of_gt_half hb hx hfix
  have hbounds := SwitchOwnTopological.fixedPoint_bounds hfix
  have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hbounds.1.le, hbounds.2.le⟩
  have hnonneg := general_delta_nonneg_of_decreasing stop κ hε hε1 h0 h1 hxunit
  linarith

/-- Strict endpoint dominance separates the general and second-overseer
fixed-point fibres at every point strictly above `1 / 2`. -/
theorem not_generalFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (_h0 : firstCan stop false ≤ secondCan stop false)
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
  · have hs1 : secondCan stop true = true := by
      cases h : secondCan stop true <;> simp_all [Bool.le_iff_imp]
    have hs0 : secondCan stop false = true := by
      rcases hstrict with hlt0 | hlt1
      · cases h : secondCan stop false <;> simp_all [Bool.lt_iff]
      · simp [hf1, Bool.lt_iff] at hlt1
    have hh : x = 1 / 2 :=
      (secondFixedPoint_iff_half_of_secondCan_eq stop b κ ε x
        (hs0.trans hs1.symm)).1 hs
    linarith
  · exact (not_generalFixedPoint_of_gt_half_of_decreasing
      stop b x κ hb hε hε1 hx hf0 hf1) hg
  · have hh : x = 1 / 2 :=
      (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε x
        (hf0.trans hf1.symm) b).1 hg
    linarith

/-- Strict endpoint dominance also separates the general and
maximum-aggregation fixed-point fibres above `1 / 2`. -/
theorem not_generalFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (GeneralFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rintro ⟨hg, ha⟩
  apply not_generalFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨hg, (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le
    h0 h1 b κ ε x).1 ha⟩

/-- Strict endpoint dominance separates the minimum-dual and second-overseer
fixed-point fibres above `1 / 2`. -/
theorem not_dualFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε x ∧ SecondFixedPoint stop b κ ε x) := by
  rintro ⟨hd, hs⟩
  apply not_generalFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε x).1 hd, hs⟩

/-- The dominated minimum-dual and dominating maximum-aggregation fixed-point
fibres are disjoint at every point strictly above `1 / 2`. -/
theorem not_dualFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ (DualFixedPoint stop b κ ε x ∧ AnyFixedPoint stop b κ ε x) := by
  rintro ⟨hd, ha⟩
  apply not_generalFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
    stop b x κ hb hε hε1 hx h0 h1 hstrict
  exact ⟨(dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε x).1 hd, ha⟩

/-- The two endpoint-dominance collapse classes cannot both have a fixed point
at the same point strictly above `1 / 2`. -/
theorem not_generalOrDual_and_secondOrAny_of_gt_half_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (b x : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 / 2 < x)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true) :
    ¬ ((GeneralFixedPoint stop b κ ε x ∨ DualFixedPoint stop b κ ε x) ∧
      (SecondFixedPoint stop b κ ε x ∨ AnyFixedPoint stop b κ ε x)) := by
  rintro ⟨hg | hg, hs | hs⟩
  · exact not_generalFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_generalFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_secondFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩
  · exact not_dualFixedPoint_and_anyFixedPoint_of_gt_half_of_endpoint_lt
      stop b x κ hb hε hε1 hx h0 h1 hstrict ⟨hg, hs⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

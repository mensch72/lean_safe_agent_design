import Trial.Power.OwnReference.AnyAggregationBranch

/-!
# Fibre classification for the "one is enough" own-reference equation

`AnyAggregationBranch` proves that a connected component projects onto every
nonnegative strength.  This module complements that projection theorem by
identifying the fixed-point fibres themselves.  Equal endpoint capabilities
give the unique fixed point `1/2` at every strength, while the two mixed
orientations put every nonnegative-strength fixed point in the upper or lower
half, respectively.  Consequently the bounded graph fibres are exactly the
unrestricted fixed-point fibres in those regimes.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- At zero strength the "one is enough" equation has exactly the fixed point
`1/2`, for every switch table and every measure parameters. -/
theorem anyFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    (ε x : ℝ) : AnyFixedPoint stop 0 κ ε x ↔ x = 1 / 2 := by
  exact SwitchOwnTopological.fixedPoint_zero_strength_iff

/-- If the two endpoint capabilities agree, the exponent gap vanishes and the
unique fixed point is `1/2` at **every** real strength, independently of the
floor and exponent. -/
theorem anyFixedPoint_iff_half_of_eq (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε x : ℝ)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    AnyFixedPoint stop b κ ε x ↔ x = 1 / 2 := by
  change x = SwitchOwnTopological.next b
    (gap κ ε (firstCan stop false || secondCan stop false))
    (gap κ ε (firstCan stop true || secondCan stop true))
    (anyMeasure stop κ ε) x ↔ x = 1 / 2
  rw [SwitchOwnTopological.next,
    any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x]
  norm_num

/-- Equal endpoint capabilities give a unique fixed point at every strength. -/
theorem existsUnique_anyFixedPoint_of_eq (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    ∃! x : ℝ, AnyFixedPoint stop b κ ε x := by
  refine ⟨1 / 2, (anyFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl, ?_⟩
  intro y hy
  exact (anyFixedPoint_iff_half_of_eq stop b κ ε y h).1 hy

/-- The zero-strength fibre is a singleton, without any hypothesis on the
switch table, floor, or exponent. -/
theorem existsUnique_anyFixedPoint_zero (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ) : ∃! x : ℝ, AnyFixedPoint stop 0 κ ε x := by
  refine ⟨1 / 2, (anyFixedPoint_zero_iff stop κ ε (1 / 2)).2 rfl, ?_⟩
  intro y hy
  exact (anyFixedPoint_zero_iff stop κ ε y).1 hy

/-- In the increasing orientation every nonnegative-strength fixed point lies
in the upper half. -/
theorem half_le_of_anyFixedPoint_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : AnyFixedPoint stop b κ ε x) : 1 / 2 ≤ x := by
  apply SwitchOwnTopological.half_le_of_fixedPoint hb _ hfix
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    have h := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨h.1.le, h.2.le⟩
  rw [any_delta_eq_of_false_true h0 h1 hε hε1 hx]
  have hle := anyMeasure_le_fullDeficit stop κ (ε := ε) hε x
  linarith

/-- In the decreasing orientation every nonnegative-strength fixed point lies
in the lower half. -/
theorem anyFixedPoint_le_half_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : AnyFixedPoint stop b κ ε x) : x ≤ 1 / 2 := by
  apply SwitchOwnTopological.le_half_of_fixedPoint hb _ hfix
  have hx : x ∈ Icc (0 : ℝ) 1 := by
    have h := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨h.1.le, h.2.le⟩
  rw [any_delta_eq_of_true_false h0 h1 hε hε1 hx]
  have hle := anyMeasure_le_fullDeficit stop κ (ε := ε) hε x
  linarith

/-- In the increasing orientation the upper bounded graph contains every
fixed point at a nonnegative strength; this is an exact fibre characterisation,
not only a statement about one connected component. -/
theorem mem_anyGraph_iff_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (b, x) ∈ SwitchOwnTopological.graph
      (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) ↔ AnyFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨_, _, _, hfix⟩
    exact hfix
  · intro hfix
    have hx := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨hb, half_le_of_anyFixedPoint_of_false_true h0 h1 hb κ hε hε1 hfix,
      hx.2.le, hfix⟩

/-- In the decreasing orientation the lower bounded graph contains every
fixed point at a nonnegative strength. -/
theorem mem_anyLowerGraph_iff_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (b, x) ∈ SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) ↔ AnyFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨_, _, _, hfix⟩
    exact hfix
  · intro hfix
    have hx := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨hb, hx.1.le, anyFixedPoint_le_half_of_true_false h0 h1 hb κ hε hε1 hfix,
      hfix⟩

/-- When the endpoint capabilities agree, the upper bounded graph is exactly
the horizontal ray at probability `1/2`. -/
theorem anyGraph_eq_horizontal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    SwitchOwnTopological.graph
      (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 1 / 2} := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, _, _, hfix⟩
    exact ⟨hb, (anyFixedPoint_iff_half_of_eq stop b κ ε x h).1 hfix⟩
  · rintro ⟨hb, rfl⟩
    refine ⟨hb, by norm_num, by norm_num, ?_⟩
    exact (anyFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl

/-- The lower bounded graph has the same explicit horizontal form when the
endpoint capabilities agree. -/
theorem anyLowerGraph_eq_horizontal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 1 / 2} := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, _, _, hfix⟩
    exact ⟨hb, (anyFixedPoint_iff_half_of_eq stop b κ ε x h).1 hfix⟩
  · rintro ⟨hb, rfl⟩
    refine ⟨hb, by norm_num, by norm_num, ?_⟩
    exact (anyFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl

/-- The concrete transfer table has non-affine start capability, but its two
endpoint continuation capabilities agree.  Hence its own-reference fibre is
the singleton `1/2` at every real strength. -/
theorem transferAnyFixedPoint_iff (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    AnyFixedPoint generalTransferStop b κ ε x ↔ x = 1 / 2 := by
  apply anyFixedPoint_iff_half_of_eq
  simp

end SafeAgents.Constrained.SwitchOwn.Aggregations

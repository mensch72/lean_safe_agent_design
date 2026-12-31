import Trial.Power.OwnReference.DualAggregation

/-!
# Fibres and connected branches for the min-of-two-affines dual

On the unit interval the dual fixed-point equation is exactly the general-stop
equation for `dualStop`.  Since both bounded graphs already restrict probability
to the unit interval, this is an equality of graphs, not merely a fibre-wise
correspondence.  The general connected-branch theorem therefore applies
verbatim to the dual equation.  This module also records the resulting fibre
classification and the constant-strength consequences in the equal-endpoint
regime.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- The upper bounded graph of the dual equation is exactly the upper bounded
graph of its auxiliary general-stop equation. -/
theorem dualGraph_eq_general_dualStop (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ) :
    SwitchOwnTopological.graph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) =
    SwitchOwnTopological.graph
      (gap κ ε (firstCan (dualStop stop) false))
      (gap κ ε (firstCan (dualStop stop) true))
      (measure (dualStop stop) κ ε) := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, hhalf, hx1, hfix⟩
    refine ⟨hb, hhalf, hx1, ?_⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx1⟩
    change DualFixedPoint stop b κ ε x at hfix
    change GeneralFixedPoint (dualStop stop) b κ ε x
    exact (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).1 hfix
  · rintro ⟨hb, hhalf, hx1, hfix⟩
    refine ⟨hb, hhalf, hx1, ?_⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx1⟩
    change GeneralFixedPoint (dualStop stop) b κ ε x at hfix
    change DualFixedPoint stop b κ ε x
    exact (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).2 hfix

/-- The lower bounded graph of the dual equation is exactly the lower bounded
graph of its auxiliary general-stop equation. -/
theorem dualLowerGraph_eq_general_dualStop (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ) :
    SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) =
    SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan (dualStop stop) false))
      (gap κ ε (firstCan (dualStop stop) true))
      (measure (dualStop stop) κ ε) := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, hx0, hhalf, hfix⟩
    refine ⟨hb, hx0, hhalf, ?_⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    change DualFixedPoint stop b κ ε x at hfix
    change GeneralFixedPoint (dualStop stop) b κ ε x
    exact (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).1 hfix
  · rintro ⟨hb, hx0, hhalf, hfix⟩
    refine ⟨hb, hx0, hhalf, ?_⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    change GeneralFixedPoint (dualStop stop) b κ ε x at hfix
    change DualFixedPoint stop b κ ε x
    exact (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).2 hfix

/-- In the increasing orientation the upper dual connected component projects
onto every nonnegative strength. -/
theorem dual_fst_connectedComponentIn_graph_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  rw [dualGraph_eq_general_dualStop]
  apply general_fst_connectedComponentIn_graph_of_increasing (dualStop stop) κ hε hε1
  · simpa using h0
  · simpa using h1

/-- In the decreasing orientation the lower dual connected component projects
onto every nonnegative strength. -/
theorem dual_fst_connectedComponentIn_lowerGraph_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  rw [dualLowerGraph_eq_general_dualStop]
  apply general_fst_connectedComponentIn_lowerGraph_of_decreasing (dualStop stop) κ hε hε1
  · simpa using h0
  · simpa using h1

/-- When the endpoint conjunctions agree, the upper dual connected component
projects onto every nonnegative strength. -/
theorem dual_fst_connectedComponentIn_graph_of_eq
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true))
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  rw [dualGraph_eq_general_dualStop]
  apply general_fst_connectedComponentIn_graph_of_firstCan_eq (dualStop stop) κ hε hε1
  simpa using h

/-- When the endpoint conjunctions agree, the lower dual connected component
also projects onto every nonnegative strength. -/
theorem dual_fst_connectedComponentIn_lowerGraph_of_eq
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true))
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  rw [dualLowerGraph_eq_general_dualStop]
  apply general_fst_connectedComponentIn_lowerGraph_of_firstCan_eq (dualStop stop) κ hε hε1
  simpa using h

/-- **Connected own-reference branch for the dual aggregation.**  For every
switch rule, positive floor `ε ≤ 1` and exponent `κ`, at least one bounded
fixed-point graph has a connected component through `(0,1/2)` whose strength
projection is exactly `[0,∞)`. -/
theorem dual_connectedBranch (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0) ∨
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false && secondCan stop false))
        (gap κ ε (firstCan stop true && secondCan stop true))
        (dualMeasure stop κ ε)) (0, 1 / 2) = Ici 0) := by
  rcases general_connectedBranch (dualStop stop) κ hε hε1 with h | h
  · left
    rw [dualGraph_eq_general_dualStop]
    exact h
  · right
    rw [dualLowerGraph_eq_general_dualStop]
    exact h

/-- Equal endpoint conjunctions give a unique dual fixed point at every real
strength, independently of the floor and exponent. -/
theorem existsUnique_dualFixedPoint_of_eq (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    ∃! x : ℝ, DualFixedPoint stop b κ ε x := by
  refine ⟨1 / 2, (dualFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl, ?_⟩
  intro y hy
  exact (dualFixedPoint_iff_half_of_eq stop b κ ε y h).1 hy

/-- The zero-strength dual fibre is a singleton for every switch table, floor
and exponent. -/
theorem existsUnique_dualFixedPoint_zero (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ) : ∃! x : ℝ, DualFixedPoint stop 0 κ ε x := by
  refine ⟨1 / 2, (dualFixedPoint_zero_iff stop κ ε (1 / 2)).2 rfl, ?_⟩
  intro y hy
  exact (dualFixedPoint_zero_iff stop κ ε y).1 hy

/-- In the increasing orientation every nonnegative-strength dual fixed point
lies in the upper half. -/
theorem half_le_of_dualFixedPoint_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : DualFixedPoint stop b κ ε x) : 1 / 2 ≤ x := by
  have hx := dualFixedPoint_mem_Icc hfix
  have hg : GeneralFixedPoint (dualStop stop) b κ ε x :=
    (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).1 hfix
  apply general_half_le_of_fixedPoint_of_nonpos (dualStop stop) hb κ ε ?_ hg
  apply general_delta_nonpos_of_increasing (dualStop stop) κ hε hε1 ?_ ?_ hx
  · simpa using h0
  · simpa using h1

/-- In the decreasing orientation every nonnegative-strength dual fixed point
lies in the lower half. -/
theorem dualFixedPoint_le_half_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfix : DualFixedPoint stop b κ ε x) : x ≤ 1 / 2 := by
  have hx := dualFixedPoint_mem_Icc hfix
  have hg : GeneralFixedPoint (dualStop stop) b κ ε x :=
    (dualFixedPoint_iff_general_dualStop stop b κ ε x hx).1 hfix
  apply general_le_half_of_fixedPoint_of_nonneg (dualStop stop) hb κ ε ?_ hg
  apply general_delta_nonneg_of_decreasing (dualStop stop) κ hε hε1 ?_ ?_ hx
  · simpa using h0
  · simpa using h1

/-- In the increasing orientation the upper bounded graph contains every dual
fixed point at nonnegative strength. -/
theorem mem_dualGraph_iff_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (b, x) ∈ SwitchOwnTopological.graph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) ↔ DualFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨_, _, _, hfix⟩
    exact hfix
  · intro hfix
    have hx := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨hb, half_le_of_dualFixedPoint_of_false_true h0 h1 hb κ hε hε1 hfix,
      hx.2.le, hfix⟩

/-- In the decreasing orientation the lower bounded graph contains every dual
fixed point at nonnegative strength. -/
theorem mem_dualLowerGraph_iff_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (b, x) ∈ SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) ↔ DualFixedPoint stop b κ ε x := by
  constructor
  · rintro ⟨_, _, _, hfix⟩
    exact hfix
  · intro hfix
    have hx := SwitchOwnTopological.fixedPoint_bounds hfix
    exact ⟨hb, hx.1.le, dualFixedPoint_le_half_of_true_false h0 h1 hb κ hε hε1 hfix,
      hfix⟩

/-- When the endpoint conjunctions agree, the upper bounded dual graph is the
horizontal ray at probability `1/2`. -/
theorem dualGraph_eq_horizontal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    SwitchOwnTopological.graph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 1 / 2} := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, _, _, hfix⟩
    exact ⟨hb, (dualFixedPoint_iff_half_of_eq stop b κ ε x h).1 hfix⟩
  · rintro ⟨hb, rfl⟩
    refine ⟨hb, by norm_num, by norm_num, ?_⟩
    exact (dualFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl

/-- The lower bounded dual graph has the same explicit horizontal form when
the endpoint conjunctions agree. -/
theorem dualLowerGraph_eq_horizontal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    SwitchOwnTopological.lowerGraph
      (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 1 / 2} := by
  ext p
  rcases p with ⟨b, x⟩
  constructor
  · rintro ⟨hb, _, _, hfix⟩
    exact ⟨hb, (dualFixedPoint_iff_half_of_eq stop b κ ε x h).1 hfix⟩
  · rintro ⟨hb, rfl⟩
    refine ⟨hb, by norm_num, by norm_num, ?_⟩
    exact (dualFixedPoint_iff_half_of_eq stop b κ ε (1 / 2) h).2 rfl

/-- With equal endpoint conjunctions the least dual fixed point is independent
of strength. -/
theorem dualLeast_strength_eq_of_eq (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualLeast stop hb₁ κ hε hε1 = dualLeast stop hb₂ κ hε hε1 := by
  rw [dualLeast_eq_half_of_eq stop hb₁ κ hε hε1 h,
    dualLeast_eq_half_of_eq stop hb₂ κ hε hε1 h]

/-- With equal endpoint conjunctions the greatest dual fixed point is
independent of strength. -/
theorem dualGreatest_strength_eq_of_eq (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualGreatest stop hb₁ κ hε hε1 = dualGreatest stop hb₂ κ hε hε1 := by
  rw [dualGreatest_eq_half_of_eq stop hb₁ κ hε hε1 h,
    dualGreatest_eq_half_of_eq stop hb₂ κ hε hε1 h]

end SafeAgents.Constrained.SwitchOwn.Aggregations

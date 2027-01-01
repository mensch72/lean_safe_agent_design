import Trial.Rules.EndlessWaypointTargetReading
import Trial.Rules.EndlessChainTwoRoomNonunique

/-!
# Reading-mechanism taxonomy for coupled level-reading rooms

The three reading mechanisms in the endless level-reading development are all
instances of the single waypoint mechanism: the staying mixture at room `i`
reads the level at `D.waypoint i`, and `D.next i` is the leaving target.  Self
reading is `waypoint i = some i`, target reading is `waypoint i = next i`, and a
missing waypoint is `waypoint i = none`.

This file proves a ranked uniqueness theorem for the whole waypoint family: if
there is a natural-number rank that strictly decreases along both the leaving
successor and the waypoint target, then positive waypoint fixed points and
coupled waypoint solutions are unique on every place, with no continuity or
contraction hypothesis.  It also proves two structural facts separating the
mechanisms and an explicit two-room example where target reading is unique
while self reading has two distinct coupled solutions for the same graph,
level law, edge value and durations.
-/

namespace SafeAgents.OpenHier.WaypointReadingTaxonomy

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.BranchingTargetReading
open SafeAgents.OpenHier.TargetReadingChain
open SafeAgents.OpenHier.BranchingWaypointTargets
open SafeAgents.OpenHier.BranchingRankedRooms

/-! ### Ranked waypoint graphs -/

/-- Waypoint branching data together with a rank that strictly decreases along
both the leaving successor and the waypoint target. -/
structure RankedWaypointBranchData (ι : Type) extends WaypointBranchData ι where
  rank : ι → ℕ
  rank_next_lt : ∀ i j, next i = some j → rank j < rank i
  rank_waypoint_lt : ∀ i j, waypoint i = some j → rank j < rank i

/-- The explicit waypoint solution, defined recursively down the rank.  Both the
waypoint target and the leaving target are either the terminal edge or rooms of
strictly smaller rank. -/
noncomputable def rankedWaypointSolution {ι : Type} (φ : ℝ → ℝ)
    (D : RankedWaypointBranchData ι) (v : ℝ) (i : ι) : ℝ :=
  waypointBranchValue φ D.toWaypointBranchData i
    (match _hw : D.waypoint i with
      | none => v
      | some j => rankedWaypointSolution φ D v j)
    (match _hn : D.next i with
      | none => v
      | some j => rankedWaypointSolution φ D v j)
termination_by D.rank i
decreasing_by
  · exact D.rank_waypoint_lt i _ _hw
  · exact D.rank_next_lt i _ _hn

/-- The explicit state-value family, including the terminal edge value `v`. -/
noncomputable def rankedWaypointStateValues {ι : Type} (φ : ℝ → ℝ)
    (D : RankedWaypointBranchData ι) (v : ℝ) : BranchRoom ι () → ℝ :=
  stateOptionValue v (rankedWaypointSolution φ D v)

/-- The one-step equation for the explicit ranked waypoint solution. -/
theorem rankedWaypointSolution_eq {ι : Type} (φ : ℝ → ℝ)
    (D : RankedWaypointBranchData ι) (v : ℝ) (i : ι) :
    rankedWaypointSolution φ D v i =
      waypointBranchValue φ D.toWaypointBranchData i
        (stateOptionValue v (rankedWaypointSolution φ D v) (D.waypoint i))
        (stateOptionValue v (rankedWaypointSolution φ D v) (D.next i)) := by
  rw [rankedWaypointSolution]
  cases hw : D.waypoint i <;> cases hn : D.next i <;> rfl

/-- The explicit ranked waypoint state family solves the waypoint fixed-point
system. -/
theorem rankedWaypointStateValues_fixed {ι : Type} (φ : ℝ → ℝ)
    (D : RankedWaypointBranchData ι) (v : ℝ) :
    WaypointBranchFixedPoints φ D.toWaypointBranchData v
      (rankedWaypointStateValues φ D v) := by
  refine ⟨rfl, ?_⟩
  intro i
  simpa only [rankedWaypointStateValues, branchOptionValue, stateOptionValue_some]
    using (rankedWaypointSolution_eq φ D v i).symm

/-- **Rank-induction uniqueness for waypoint reading.**  Any two waypoint fixed
points on a ranked waypoint graph coincide.  No probability, continuity or
contraction hypothesis is used. -/
theorem waypointBranchFixedPoints_unique_of_ranked {ι : Type}
    {φ : ℝ → ℝ} {D : RankedWaypointBranchData ι} {v : ℝ}
    {w w' : BranchRoom ι () → ℝ}
    (hw : WaypointBranchFixedPoints φ D.toWaypointBranchData v w)
    (hw' : WaypointBranchFixedPoints φ D.toWaypointBranchData v w') :
    w = w' := by
  have key : ∀ n : ℕ, ∀ j : ι, D.rank j = n → w (some j) = w' (some j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        have hnext_eq : w (D.next j) = w' (D.next j) := by
          cases hnext : D.next j with
          | none => exact hw.1.trans hw'.1.symm
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_next_lt j k hnext
                omega
              exact ih (D.rank k) hlt k rfl
        have hway_eq : w (D.waypoint j) = w' (D.waypoint j) := by
          cases hway : D.waypoint j with
          | none => exact hw.1.trans hw'.1.symm
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_waypoint_lt j k hway
                omega
              exact ih (D.rank k) hlt k rfl
        have h := hw.2 j
        have h' := hw'.2 j
        dsimp only [branchOptionValue] at h h'
        rw [hway_eq, hnext_eq] at h
        exact h.symm.trans h'
  funext x
  cases x with
  | none => exact hw.1.trans hw'.1.symm
  | some i => exact key (D.rank i) i rfl

/-! ### Positivity and interval bounds for ranked waypoint solutions -/

/-- The waypoint room value stays in the closed interval between `1` and its
outside (leaving) value. -/
theorem waypointBranchValue_mem_Icc {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {i : ι} {target outside : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : 0 ≤ D.d₀ i) (hd₁ : 0 ≤ D.d₁ i) (hd₂ : 0 ≤ D.d₂ i)
    (houtside : 0 < outside) :
    waypointBranchValue φ D i target outside ∈ Icc (min 1 outside) (max 1 outside) := by
  simpa only [waypointBranchValue] using
    targetRoomMap_mem_Icc (φ := φ) (d₀ := D.d₀ i) (d₁ := D.d₁ i) (d₂ := D.d₂ i)
      (t := target) (v := outside) hφ hd₀ hd₁ hd₂ houtside

/-- Every explicit ranked waypoint value lies between `1` and the terminal edge
value whenever the level law is probability-valued and durations are
nonnegative. -/
theorem rankedWaypointSolution_mem_roomInterval {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedWaypointBranchData ι)
    {v : ℝ} (hv : 0 < v) (hd₀ : ∀ i, 0 ≤ D.d₀ i)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) (i : ι) :
    rankedWaypointSolution φ D v i ∈ Icc (min 1 v) (max 1 v) := by
  have key : ∀ n : ℕ, ∀ j : ι, D.rank j = n →
      rankedWaypointSolution φ D v j ∈ Icc (min 1 v) (max 1 v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        rw [rankedWaypointSolution_eq]
        have hout : stateOptionValue v (rankedWaypointSolution φ D v) (D.next j) ∈
            Icc (min 1 v) (max 1 v) := by
          cases hnext : D.next j with
          | none => exact edge_mem_roomInterval v
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_next_lt j k hnext
                omega
              exact ih (D.rank k) hlt k rfl
        have htar : stateOptionValue v (rankedWaypointSolution φ D v) (D.waypoint j) ∈
            Icc (min 1 v) (max 1 v) := by
          cases hway : D.waypoint j with
          | none => exact edge_mem_roomInterval v
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_waypoint_lt j k hway
                omega
              exact ih (D.rank k) hlt k rfl
        have hpos : 0 < stateOptionValue v (rankedWaypointSolution φ D v) (D.next j) :=
          pos_of_mem_roomInterval hv hout
        have hmem := waypointBranchValue_mem_Icc (φ := φ) (D := D.toWaypointBranchData)
          (i := j)
          (target := stateOptionValue v (rankedWaypointSolution φ D v) (D.waypoint j))
          (outside := stateOptionValue v (rankedWaypointSolution φ D v) (D.next j))
          hφ (hd₀ j) (hd₁ j) (hd₂ j) hpos
        exact roomInterval_subset hout hmem
  exact key (D.rank i) i rfl

/-- Every explicit ranked waypoint value is positive. -/
theorem rankedWaypointSolution_pos {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedWaypointBranchData ι)
    {v : ℝ} (hv : 0 < v) (hd₀ : ∀ i, 0 ≤ D.d₀ i)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) (i : ι) :
    0 < rankedWaypointSolution φ D v i :=
  pos_of_mem_roomInterval hv
    (rankedWaypointSolution_mem_roomInterval hφ D hv hd₀ hd₁ hd₂ i)

/-- The explicit ranked waypoint state family is strictly positive. -/
theorem rankedWaypointStateValues_pos {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedWaypointBranchData ι)
    {v : ℝ} (hv : 0 < v) (hd₀ : ∀ i, 0 ≤ D.d₀ i)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    BranchPositive (rankedWaypointStateValues φ D v) := by
  intro x
  cases x with
  | none => exact hv
  | some i => exact rankedWaypointSolution_pos hφ D hv hd₀ hd₁ hd₂ i

/-! ### Coupled waypoint solutions on ranked graphs -/

/-- Every coupled waypoint solution has unit goal count at every retained place. -/
theorem moveCoupledWaypointBranch_counts_eq_one {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledWaypointBranch φ D v p V L)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι)) :
    V () s = 1 := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData at hc
  exact branchCoupled_counts_eq_one D.toBranchData
    (fun i => φ (L (branchSit (D.waypoint i)))) v hc hs

/-- The policy at every room of a coupled waypoint solution is uniform. -/
theorem moveCoupledWaypointBranch_policy_room {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledWaypointBranch φ D v p V L) (i : ι) (a : Bool) :
    p (branchSit (some i)) a = uniformPolicyBranch (branchSit (some i)) a := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData at hc
  exact branchCoupled_policy_room D.toBranchData
    (fun i => φ (L (branchSit (D.waypoint i)))) v hc i a

/-- **Ranked waypoint coupling has unique levels, counts and policies on every
place.**  This generalizes ranked target-reading uniqueness to arbitrary
waypoint selectors and needs no continuity or contraction assumption. -/
theorem moveCoupledWaypointBranch_unique_on_places_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : RankedWaypointBranchData ι} {v : ℝ}
    {p p' : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L L' : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledWaypointBranch φ D.toWaypointBranchData v p V L)
    (hc' : MoveCoupledWaypointBranch φ D.toWaypointBranchData v p' V' L') :
    (∀ s ∈ branchPlaces (ι := ι), L s = L' s) ∧
      (∀ s ∈ branchPlaces (ι := ι), V () s = V' () s) ∧
      (∀ i : ι, ∀ a : Bool,
        p (branchSit (some i)) a = p' (branchSit (some i)) a) := by
  have hlow := waypointBranchFixedPoints_unique_of_ranked
    (moveCoupledWaypointBranch_fixedPoints hφ hd₁ hd₂ hc).2
    (moveCoupledWaypointBranch_fixedPoints hφ hd₁ hd₂ hc').2
  have hlevel (x : BranchRoom ι ()) : L (branchSit x) = L' (branchSit x) := by
    apply lowOf_inj one_ne_zero
    have h := congrFun hlow x
    simpa only [branchLowVals, lowValues] using h
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
    exact hlevel x
  · intro s hs
    rw [moveCoupledWaypointBranch_counts_eq_one hc hs,
      moveCoupledWaypointBranch_counts_eq_one hc' hs]
  · intro i a
    exact (moveCoupledWaypointBranch_policy_room hc i a).trans
      (moveCoupledWaypointBranch_policy_room hc' i a).symm

/-- On a ranked waypoint graph, the explicit recursive fixed point gives the
canonical coupled waypoint solution. -/
theorem moveCoupledWaypointBranch_exists_canonical_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RankedWaypointBranchData ι) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i)
    (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    WaypointBranchFixedPoints φ D.toWaypointBranchData v
        (rankedWaypointStateValues φ D v) ∧
      MoveCoupledWaypointBranch φ D.toWaypointBranchData v uniformPolicyBranch
        unitCountsBranch (canonicalBranchLevel (rankedWaypointStateValues φ D v)) := by
  have hpos := rankedWaypointStateValues_pos hφ D hv hd₀ hd₁ hd₂
  have hfix := rankedWaypointStateValues_fixed φ D v
  exact ⟨hfix, moveCoupledWaypointBranch_of_fixedPoints hφ hd₁ hd₂ hpos hfix⟩

/-- Existence of a coupled waypoint solution on every ranked waypoint graph. -/
theorem moveCoupledWaypointBranch_exists_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RankedWaypointBranchData ι) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i)
    (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    ∃ p V L, MoveCoupledWaypointBranch φ D.toWaypointBranchData v p V L := by
  have h := (moveCoupledWaypointBranch_exists_canonical_of_ranked hφ D hv hd₀ hd₁ hd₂).2
  exact ⟨uniformPolicyBranch, unitCountsBranch,
    canonicalBranchLevel (rankedWaypointStateValues φ D v), h⟩

/-! ### Reading-mechanism instances and a structural obstruction -/

/-- Self reading is the waypoint instance `waypoint i = some i`. -/
theorem moveCoupledWaypointBranch_self_iff_moveCoupledBranch {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (D : WaypointBranchData ι)
    (hself : ∀ i, D.waypoint i = some i) (v : ℝ)
    (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ)
    (L : Sit Unit (BranchRoom ι) → ℝ) :
    MoveCoupledWaypointBranch φ D v p V L ↔
      MoveCoupledBranch φ D.toBranchData v p V L := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData MoveCoupledBranch branchLevelData
  simp only [hself]

/-- Target reading is the waypoint instance `waypoint i = next i`. -/
theorem moveCoupledWaypointBranch_target_iff_moveCoupledTargetBranch {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (D : WaypointBranchData ι)
    (htarget : ∀ i, D.waypoint i = D.next i) (v : ℝ)
    (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ)
    (L : Sit Unit (BranchRoom ι) → ℝ) :
    MoveCoupledWaypointBranch φ D v p V L ↔
      MoveCoupledTargetBranch φ D.toBranchData v p V L := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData
    MoveCoupledTargetBranch targetBranchLevelData
  simp only [htarget]

/-- Any ranked branching graph gives a ranked target-reading waypoint graph. -/
def rankedWaypointDataOfTarget {ι : Type} (D : RankedBranchData ι) :
    RankedWaypointBranchData ι where
  toWaypointBranchData :=
    { next := D.next
      d₀ := D.d₀
      d₁ := D.d₁
      d₂ := D.d₂
      waypoint := fun i => D.next i }
  rank := D.rank
  rank_next_lt := D.rank_next_lt
  rank_waypoint_lt := fun i j h => D.rank_next_lt i j h

/-- The ranked waypoint theorem specializes to ranked target-reading
uniqueness. -/
theorem targetBranchFixedPoints_unique_via_waypoint {ι : Type}
    {φ : ℝ → ℝ} {D : RankedBranchData ι} {v : ℝ}
    {w w' : BranchRoom ι () → ℝ}
    (hw : TargetBranchFixedPoints φ D.toBranchData v w)
    (hw' : TargetBranchFixedPoints φ D.toBranchData v w') : w = w' := by
  let D' := rankedWaypointDataOfTarget D
  have htarget : ∀ i, D'.toWaypointBranchData.waypoint i = D'.toWaypointBranchData.next i :=
    fun _ => rfl
  have h1 : WaypointBranchFixedPoints φ D'.toWaypointBranchData v w :=
    (waypointBranchFixedPoints_target_iff (D := D'.toWaypointBranchData) htarget).2 hw
  have h2 : WaypointBranchFixedPoints φ D'.toWaypointBranchData v w' :=
    (waypointBranchFixedPoints_target_iff (D := D'.toWaypointBranchData) htarget).2 hw'
  exact waypointBranchFixedPoints_unique_of_ranked h1 h2

/-- Self reading can never satisfy the rank-decrease hypothesis on a nonempty
room type: a room reading itself would have to have strictly smaller rank than
itself. -/
theorem selfReading_not_ranked {ι : Type} [Nonempty ι] :
    ¬ ∃ D : RankedWaypointBranchData ι, ∀ i, D.waypoint i = some i := by
  rintro ⟨D, hself⟩
  let i : ι := Classical.arbitrary ι
  exact absurd (D.rank_waypoint_lt i i (hself i)) (lt_irrefl _)

end SafeAgents.OpenHier.WaypointReadingTaxonomy

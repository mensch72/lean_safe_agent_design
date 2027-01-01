import Trial.Rules.EndlessBranchingLevelReadingKernel
import Trial.Rules.EndlessTargetReadingChain
import Trial.Rules.EndlessBranchingRankedRooms

/-!
# Target-reading rooms on branching graphs

In the self-reading branching kernel, the staying weight at room `i` reads the
level at `some i`.  Here it reads the level at the leaving target `D.next i`.
The leaving action has the same target, so the scalar room map is explicit and
does not depend on the room's own value.  The coupled-model correspondence is
proved for arbitrary finite `BranchData`; ranked data are needed only for the
explicit recursive solution.
-/

namespace SafeAgents.OpenHier.BranchingTargetReading

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.TargetReadingChain
open SafeAgents.WholeLow

/-- Branching data whose staying weights read the levels at their leaving targets. -/
noncomputable def targetBranchLevelData {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (v : ℝ) (x : BranchRoom ι () → ℝ) : OpenHier Unit Unit Bool Unit (BranchRoom ι) :=
  branchOpenData D (fun i => φ (x (D.next i))) v

/-- A coupled branching solution with target-reading staying weights. -/
def MoveCoupledTargetBranch {ι : Type} [Fintype ι] (φ : ℝ → ℝ) (D : BranchData ι)
    (v : ℝ) (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ) (L : Sit Unit (BranchRoom ι) → ℝ) : Prop :=
  Coupled (targetBranchLevelData φ D v (fun x => L (branchSit x)))
    (branchPlaces (ι := ι)) p V L

/-- The explicit value of a target-reading room.  The target value is used both
as the count whose level selects the staying mixture and as the leaving value. -/
noncomputable def targetBranchValue {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (i : ι) (target : ℝ) : ℝ :=
  targetRoomMap φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
    (expFactor 1 (D.d₂ i)) target target

/-- The edge equation and the explicit target-reading equation at every room. -/
def TargetBranchFixedPoints {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (v : ℝ) (w : BranchRoom ι () → ℝ) : Prop :=
  w none = v ∧ ∀ i, targetBranchValue φ D i (w (D.next i)) = w (some i)

/-- Any family of room-wise `mixedLowStep` equations gives a steady uniform-policy
branching model.  This is the algebraic bridge used by both reading conventions. -/
theorem branchSteady_of_mixedLowStep {ι : Type} [Fintype ι]
    (D : BranchData ι) (q : ι → ℝ) (v : ℝ) {w : BranchRoom ι () → ℝ}
    (hw : BranchPositive w) (hedge : w none = v)
    (hstep : ∀ i, w (some i) = mixedLowStep (q i) (D.d₁ i) (D.d₂ i) (D.d₀ i)
      (w (D.next i)) (w (some i))) :
    (branchOpenData D q v).Steady (branchPlaces (ι := ι))
      uniformPolicyBranch unitCountsBranch (branchVals w) := by
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      exact le_rfl
    · intro g s hs μ hμ
      rw [branch_no_hand D q v hs] at hμ
      simp at hμ
    · intro g s hs hn he
      rw [branch_eq_edge D q v hs he]
      rfl
    · intro g ix up hs hm
      obtain ⟨i, h⟩ := branch_eq_moves D q v hs hm
      cases h
      simp [unitCountsBranch, branchOpenData, branchHierarchy, branchModel]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
      rw [branchVals_sit]
      exact hw x
    · intro s hs μ hμ
      rw [branch_no_hand D q v hs] at hμ
      simp at hμ
    · intro s hs hn he
      rw [branch_eq_edge D q v hs he, branchVals_sit]
      exact hedge
    · intro ix up hs hm
      obtain ⟨i, h⟩ := branch_eq_moves D q v hs hm
      cases h
      exact branch_room_move_eq D q v i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := branch_eq_moves D q v hs hm
    cases h
    change 1 / 2 = (branchOpenData D q v).ruleOf (branchVals w) (branchSit (some i)) a
    exact (branch_ruleOf_eq_half D q v i (branchVals w) a).symm

/-- Positive target-reading scalar fixed points give the canonical coupled solution. -/
theorem moveCoupledTargetBranch_of_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w)
    (hfixed : TargetBranchFixedPoints φ D v w) :
    MoveCoupledTargetBranch φ D v uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel w) := by
  let q : ι → ℝ := fun i => φ (levelL 1 (w (D.next i)))
  have hstep (i : ι) : w (some i) = mixedLowStep (q i) (D.d₁ i) (D.d₂ i) (D.d₀ i)
      (w (D.next i)) (w (some i)) := by
    have hroom : roomValueMap (expFactor 1 (D.d₀ i)) (w (D.next i))
        (mixedDiscount (q i) (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i))) =
        w (some i) := by
      simpa [q, targetBranchValue, targetRoomMap, levelDiscount] using hfixed.2 i
    exact (roomValueMap_expFactor_eq_iff_mixedLowStep (q := q i)
      (d₁ := D.d₁ i) (d₂ := D.d₂ i) (d₀ := D.d₀ i)
      (v := w (D.next i)) (w := w (some i))
      (hφ _) (hd₁ i) (hd₂ i)).1 hroom
  have hs := branchSteady_of_mixedLowStep D q v hw hfixed.1 hstep
  have hc := coupled_of_steady_of_global_pos
    (N := branchOpenData D q v) (by norm_num [branchOpenData, unitMetric])
    (branchVals_pos hw) hs
  change Coupled (branchOpenData D q v) (branchPlaces (ι := ι))
    uniformPolicyBranch unitCountsBranch (canonicalBranchLevel w) at hc
  unfold MoveCoupledTargetBranch targetBranchLevelData
  simpa only [q, canonicalBranchLevel_sit] using hc

/-! ### Generic facts for an arbitrary branching kernel -/

/-- The edge low value is prescribed for every coupled branching kernel. -/
theorem branchCoupled_lowValues_edge {ι : Type} [Fintype ι]
    (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : Coupled (branchOpenData D q v) (branchPlaces (ι := ι)) p V L) :
    branchLowVals L none = v := by
  have h := hc.levels.edge (branchSit (none : BranchRoom ι ()))
    (branchSit_mem none) (branch_no_hand D q v (branchSit_mem none))
    (branch_edge_away D q v)
  simpa [branchLowVals, lowValues, branchOpenData, branchSit] using h

/-- Every coupled branching kernel has unit goal count at every retained place. -/
theorem branchCoupled_counts_eq_one {ι : Type} [Fintype ι]
    (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : Coupled (branchOpenData D q v) (branchPlaces (ι := ι)) p V L)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι)) : V () s = 1 := by
  obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
  cases x with
  | none =>
      have h := hc.counts.edge () (branchSit (none : BranchRoom ι ()))
        (branchSit_mem none) (branch_no_hand D q v (branchSit_mem none))
        (branch_edge_away D q v)
      simpa [branchOpenData] using h
  | some i => exact branch_counts_room D q v hc i

/-- The policy at every room is uniform for every coupled branching kernel. -/
theorem branchCoupled_policy_room {ι : Type} [Fintype ι]
    (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : Coupled (branchOpenData D q v) (branchPlaces (ι := ι)) p V L)
    (i : ι) (a : Bool) :
    p (branchSit (some i)) a = uniformPolicyBranch (branchSit (some i)) a := by
  simpa only [uniformPolicyBranch] using
    (hc.rule (branchSit (some i)) (branchSit_mem (some i))
      (branch_moves_room D q v i) a).trans (branch_ruleOfLevels_eq_half D q v i L a)

/-- Every target-reading coupled solution gives positive low values satisfying the
explicit target-reading scalar system. -/
theorem moveCoupledTargetBranch_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledTargetBranch φ D v p V L) :
    BranchPositive (branchLowVals L) ∧ TargetBranchFixedPoints φ D v (branchLowVals L) := by
  let w := branchLowVals L
  have hw : BranchPositive w := fun x => lowOf_pos 1 _
  have hlevel (x : BranchRoom ι ()) : levelL 1 (w x) = L (branchSit x) := by
    dsimp [w, branchLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold MoveCoupledTargetBranch targetBranchLevelData at hc
  have hwedge : w none = v := by
    simpa only [w] using branchCoupled_lowValues_edge D _ v hc
  have hc' : Coupled
      (branchOpenData D (fun i => φ (levelL 1 (w (D.next i)))) v)
      (branchPlaces (ι := ι)) p V L := by
    simpa only [hlevel] using hc
  change BranchPositive w ∧ TargetBranchFixedPoints φ D v w
  refine ⟨hw, hwedge, ?_⟩
  intro i
  have hV : V () (branchSit (some i)) = 1 := branch_counts_room D _ v hc' i
  have hp (a : Bool) : p (branchSit (some i)) a = 1 / 2 :=
    (hc'.rule (branchSit (some i)) (branchSit_mem (some i))
      (branch_moves_room D _ v i) a).trans (branch_ruleOfLevels_eq_half D _ v i L a)
  have hmove := hc'.levels.move (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) []
    (branchSit_mem (some i)) (branch_moves_room D _ v i)
  change w (some i) = ∑ a ∈ (Finset.univ : Finset Bool), p (branchSit (some i)) a *
    (branchOpenData D (fun j => φ (levelL 1 (w (D.next j)))) v).lowAfter
      V (lowValues 1 L) (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] a at hmove
  rw [Fintype.sum_bool, hp false, hp true,
    branch_lowAfter_room_false D _ v i hV
      (show lowValues 1 L (branchSit (D.next i)) = w (D.next i) from rfl),
    branch_lowAfter_room_true D _ v i hV
      (show lowValues 1 L (branchSit (some i)) = w (some i) from rfl)] at hmove
  have hstep : w (some i) = mixedLowStep (φ (levelL 1 (w (D.next i))))
      (D.d₁ i) (D.d₂ i) (D.d₀ i) (w (D.next i)) (w (some i)) := by
    unfold mixedLowStep
    linear_combination hmove
  have hroom := (roomValueMap_expFactor_eq_iff_mixedLowStep
    (q := φ (levelL 1 (w (D.next i)))) (d₁ := D.d₁ i) (d₂ := D.d₂ i)
    (d₀ := D.d₀ i) (v := w (D.next i)) (w := w (some i))
    (hφ _) (hd₁ i) (hd₂ i)).2 hstep
  simpa only [targetBranchValue, targetRoomMap, levelDiscount] using hroom

/-- For canonical levels, target-reading coupling is exactly the explicit scalar system. -/
theorem moveCoupledTargetBranch_canonical_iff_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w) :
    MoveCoupledTargetBranch φ D v uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w) ↔ TargetBranchFixedPoints φ D v w := by
  constructor
  · intro hc
    have h := moveCoupledTargetBranch_fixedPoints hφ hd₁ hd₂ hc
    rw [branchLowVals_canonicalBranchLevel hw] at h
    exact h.2
  · intro hfixed
    exact moveCoupledTargetBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed

/-- Coupled target-reading existence is equivalent to a positive scalar solution. -/
theorem moveCoupledTargetBranch_exists_iff_positive_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    (∃ p V L, MoveCoupledTargetBranch φ D v p V L) ↔
      ∃ w : BranchRoom ι () → ℝ, BranchPositive w ∧ TargetBranchFixedPoints φ D v w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := moveCoupledTargetBranch_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨branchLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel w,
      moveCoupledTargetBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

/-- A constant level law makes target reading and self reading definitionally agree. -/
theorem moveCoupledTargetBranch_iff_moveCoupledBranch_of_constant {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {c : ℝ} (hφ : ∀ x, φ x = c) (D : BranchData ι) (v : ℝ)
    (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ) (L : Sit Unit (BranchRoom ι) → ℝ) :
    MoveCoupledTargetBranch φ D v p V L ↔ MoveCoupledBranch φ D v p V L := by
  unfold MoveCoupledTargetBranch targetBranchLevelData MoveCoupledBranch branchLevelData
  simp only [hφ]

/-- Branching data with a strictly decreasing rank certificate. -/
structure RankedBranchData (ι : Type) extends BranchData ι where
  rank : ι → ℕ
  rank_next_lt : ∀ i j, next i = some j → rank j < rank i

/-- Values on rooms and their common terminal edge. -/
def targetStateValues {ι : Type} (v : ℝ) (w : ι → ℝ) : BranchRoom ι () → ℝ
  | none => v
  | some i => w i

@[simp] theorem targetStateValues_none {ι : Type} (v : ℝ) (w : ι → ℝ) :
    targetStateValues v w none = v := rfl

@[simp] theorem targetStateValues_some {ι : Type} (v : ℝ) (w : ι → ℝ) (i : ι) :
    targetStateValues v w (some i) = w i := rfl

/-- The explicit target-reading solution on an arbitrary ranked branching graph.
Only the successor is recursive, and the result type is non-dependent. -/
noncomputable def rankedTargetSolution {ι : Type} (φ : ℝ → ℝ)
    (D : RankedBranchData ι) (v : ℝ) (i : ι) : ℝ :=
  targetBranchValue φ D.toBranchData i
    (match _h : D.next i with
      | none => v
      | some j => rankedTargetSolution φ D v j)
termination_by D.rank i
decreasing_by
  exact D.rank_next_lt i j _h

/-- The one-step equation for the explicit ranked target-reading solution. -/
theorem rankedTargetSolution_eq {ι : Type} (φ : ℝ → ℝ)
    (D : RankedBranchData ι) (v : ℝ) (i : ι) :
    rankedTargetSolution φ D v i = targetBranchValue φ D.toBranchData i
      (targetStateValues v (rankedTargetSolution φ D v) (D.next i)) := by
  rw [rankedTargetSolution]
  cases h : D.next i <;> rfl

/-- The explicit ranked state family, including the prescribed terminal edge. -/
noncomputable def rankedTargetStateValues {ι : Type} (φ : ℝ → ℝ)
    (D : RankedBranchData ι) (v : ℝ) : BranchRoom ι () → ℝ :=
  targetStateValues v (rankedTargetSolution φ D v)

/-- The explicit ranked state family solves the target-reading scalar system. -/
theorem rankedTargetStateValues_fixed {ι : Type} (φ : ℝ → ℝ)
    (D : RankedBranchData ι) (v : ℝ) :
    TargetBranchFixedPoints φ D.toBranchData v (rankedTargetStateValues φ D v) := by
  refine ⟨rfl, ?_⟩
  intro i
  exact (rankedTargetSolution_eq φ D v i).symm

/-- Rank induction gives uniqueness for target-reading fixed points.  No
probability, continuity, or contraction hypothesis is needed. -/
theorem targetBranchFixedPoints_unique_of_ranked {ι : Type} {φ : ℝ → ℝ}
    {D : RankedBranchData ι} {v : ℝ} {w w' : BranchRoom ι () → ℝ}
    (hw : TargetBranchFixedPoints φ D.toBranchData v w)
    (hw' : TargetBranchFixedPoints φ D.toBranchData v w') : w = w' := by
  have key : ∀ n : ℕ, ∀ j : ι, D.rank j = n → w (some j) = w' (some j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        have hout : w (D.next j) = w' (D.next j) := by
          cases hnext : D.next j with
          | none =>
              exact hw.1.trans hw'.1.symm
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_next_lt j k hnext
                omega
              exact ih (D.rank k) hlt k rfl
        have h := hw.2 j
        rw [hout] at h
        exact h.symm.trans (hw'.2 j)
  funext x
  cases x with
  | none => exact hw.1.trans hw'.1.symm
  | some i => exact key (D.rank i) i rfl

/-- Every explicit ranked target value lies in the common interval between `1`
and the terminal edge value. -/
theorem rankedTargetSolution_mem_roomInterval {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedBranchData ι) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (i : ι) : rankedTargetSolution φ D v i ∈ Icc (min 1 v) (max 1 v) := by
  have key : ∀ n : ℕ, ∀ j : ι, D.rank j = n →
      rankedTargetSolution φ D v j ∈ Icc (min 1 v) (max 1 v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        rw [rankedTargetSolution_eq]
        let z := targetStateValues v (rankedTargetSolution φ D v) (D.next j)
        change targetBranchValue φ D.toBranchData j z ∈ Icc (min 1 v) (max 1 v)
        have hz : z ∈ Icc (min 1 v) (max 1 v) := by
          dsimp [z]
          cases hnext : D.next j with
          | none => exact SafeAgents.OpenHier.BranchingRankedRooms.edge_mem_roomInterval v
          | some k =>
              have hlt : D.rank k < n := by
                have h := D.rank_next_lt j k hnext
                omega
              exact ih (D.rank k) hlt k rfl
        have hzpos : 0 < z :=
          SafeAgents.OpenHier.BranchingRankedRooms.pos_of_mem_roomInterval hv hz
        have hlocal : targetBranchValue φ D.toBranchData j z ∈ Icc (min 1 z) (max 1 z) := by
          simpa only [targetBranchValue] using
            (targetRoomMap_mem_Icc (φ := φ) (d₀ := D.d₀ j) (d₁ := D.d₁ j)
              (d₂ := D.d₂ j) (t := z) (v := z) hφ (hd₀ j) (hd₁ j) (hd₂ j) hzpos)
        exact SafeAgents.OpenHier.BranchingRankedRooms.roomInterval_subset hz hlocal
  exact key (D.rank i) i rfl

/-- Every explicit ranked target value is positive. -/
theorem rankedTargetSolution_pos {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedBranchData ι) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (i : ι) : 0 < rankedTargetSolution φ D v i :=
  SafeAgents.OpenHier.BranchingRankedRooms.pos_of_mem_roomInterval hv
    (rankedTargetSolution_mem_roomInterval hφ D hv hd₀ hd₁ hd₂ i)

/-- The explicit ranked state family, including its edge, is strictly positive. -/
theorem rankedTargetStateValues_pos {ι : Type} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedBranchData ι) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    BranchPositive (rankedTargetStateValues φ D v) := by
  intro x
  cases x with
  | none => exact hv
  | some i => exact rankedTargetSolution_pos hφ D hv hd₀ hd₁ hd₂ i

/-- Every ranked target-reading fixed point equals the explicit recursive solution. -/
theorem eq_rankedTargetStateValues_of_fixed {ι : Type} {φ : ℝ → ℝ}
    {D : RankedBranchData ι} {v : ℝ} {w : BranchRoom ι () → ℝ}
    (hw : TargetBranchFixedPoints φ D.toBranchData v w) :
    w = rankedTargetStateValues φ D v :=
  targetBranchFixedPoints_unique_of_ranked hw (rankedTargetStateValues_fixed φ D v)

/-- Every target-reading coupled solution has unit count at every retained place. -/
theorem moveCoupledTargetBranch_counts_eq_one {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledTargetBranch φ D v p V L)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι)) : V () s = 1 := by
  unfold MoveCoupledTargetBranch targetBranchLevelData at hc
  exact branchCoupled_counts_eq_one D _ v hc hs

/-- The policy at every room of a target-reading coupled solution is uniform. -/
theorem moveCoupledTargetBranch_policy_room {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledTargetBranch φ D v p V L) (i : ι) (a : Bool) :
    p (branchSit (some i)) a = uniformPolicyBranch (branchSit (some i)) a := by
  unfold MoveCoupledTargetBranch targetBranchLevelData at hc
  exact branchCoupled_policy_room D _ v hc i a

/-- Explicit canonical coupled existence on every finite ranked branching graph. -/
theorem moveCoupledTargetBranch_exists_canonical_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedBranchData ι)
    {v : ℝ} (hv : 0 < v) (hd₀ : ∀ i, 0 ≤ D.d₀ i)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    ∃ w : BranchRoom ι () → ℝ, BranchPositive w ∧
      TargetBranchFixedPoints φ D.toBranchData v w ∧
      MoveCoupledTargetBranch φ D.toBranchData v uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w) := by
  refine ⟨rankedTargetStateValues φ D v,
    rankedTargetStateValues_pos hφ D hv hd₀ hd₁ hd₂,
    rankedTargetStateValues_fixed φ D v, ?_⟩
  exact moveCoupledTargetBranch_of_fixedPoints hφ hd₁ hd₂
    (rankedTargetStateValues_pos hφ D hv hd₀ hd₁ hd₂)
    (rankedTargetStateValues_fixed φ D v)

/-- Coupled existence on a finite ranked graph needs no continuity or contraction. -/
theorem moveCoupledTargetBranch_exists_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RankedBranchData ι)
    {v : ℝ} (hv : 0 < v) (hd₀ : ∀ i, 0 ≤ D.d₀ i)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    ∃ p V L, MoveCoupledTargetBranch φ D.toBranchData v p V L := by
  obtain ⟨w, _hw, _hfixed, hc⟩ :=
    moveCoupledTargetBranch_exists_canonical_of_ranked hφ D hv hd₀ hd₁ hd₂
  exact ⟨uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel w, hc⟩

/-- Any two coupled target-reading solutions on ranked data have the same low values. -/
theorem moveCoupledTargetBranch_unique_values_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : RankedBranchData ι} {v : ℝ}
    {p p' : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L L' : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledTargetBranch φ D.toBranchData v p V L)
    (hc' : MoveCoupledTargetBranch φ D.toBranchData v p' V' L') :
    branchLowVals L = branchLowVals L' :=
  targetBranchFixedPoints_unique_of_ranked
    (moveCoupledTargetBranch_fixedPoints hφ hd₁ hd₂ hc).2
    (moveCoupledTargetBranch_fixedPoints hφ hd₁ hd₂ hc').2

/-- Ranked target-reading coupling has unique levels and counts on every place,
and unique (uniform) policies at every room. -/
theorem moveCoupledTargetBranch_unique_on_places_of_ranked {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : RankedBranchData ι} {v : ℝ}
    {p p' : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L L' : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledTargetBranch φ D.toBranchData v p V L)
    (hc' : MoveCoupledTargetBranch φ D.toBranchData v p' V' L') :
    (∀ s ∈ branchPlaces (ι := ι), L s = L' s) ∧
      (∀ s ∈ branchPlaces (ι := ι), V () s = V' () s) ∧
      (∀ i : ι, ∀ a, p (branchSit (some i)) a = p' (branchSit (some i)) a) := by
  have hlow := moveCoupledTargetBranch_unique_values_of_ranked hφ hd₁ hd₂ hc hc'
  have hlevel (x : BranchRoom ι ()) : L (branchSit x) = L' (branchSit x) :=
    lowOf_inj one_ne_zero (congrFun hlow x)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
    exact hlevel x
  · intro s hs
    rw [moveCoupledTargetBranch_counts_eq_one hc hs,
      moveCoupledTargetBranch_counts_eq_one hc' hs]
  · intro i a
    exact (moveCoupledTargetBranch_policy_room hc i a).trans
      (moveCoupledTargetBranch_policy_room hc' i a).symm

end SafeAgents.OpenHier.BranchingTargetReading

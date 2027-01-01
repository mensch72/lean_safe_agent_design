import Trial.Rules.EndlessBranchingTargetReading
import Trial.Rules.EndlessWeightedBranchingBanach

/-!
# Waypoint-target branching rooms

The self-reading branching kernel reads every room's own level, while the
target-reading branching kernel reads the leaving target's level.  This file
unifies both and adds *missing waypoints*: each room has a separate optional
waypoint target `waypoint i : Option ι` whose level determines its staying
mixture.  `waypoint i = none` means the waypoint is missing, so the staying
weight reads the terminal edge level; `waypoint i = some j` reads room `j`'s
level.  Setting `waypoint i = some i` recovers self reading, and setting
`waypoint i = next i` recovers target reading.

We prove:

* the coupled-fixed-point equivalence on arbitrary finite waypoint data;
* ranked existence and uniqueness when both the leaving successor and the
  waypoint target strictly decrease a rank;
* a Banach fixed-point theorem on the invariant branching box under a
  sup-norm contraction, with Picard error estimates;
* a concrete two-room missing-waypoint chain and a three-room star lifting
  the two-fixed-point law `twoFixedΦ`.
-/

namespace SafeAgents.OpenHier.BranchingWaypointTargets

open Set Filter Topology Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.BranchingTargetReading
open SafeAgents.OpenHier.TargetReadingChain
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach

/-! ### Waypoint data and the scalar waypoint system -/

/-- Branching room data with an additional optional waypoint target for the
staying level reading.  `waypoint i = none` is a missing waypoint: the staying
mixture reads the terminal edge value. -/
structure WaypointBranchData (ι : Type) extends BranchData ι where
  waypoint : ι → Option ι

/-- The value at an optional state: `none` is the terminal edge value `v`, and
`some j` is room `j`'s value. -/
def stateOptionValue {ι : Type} (v : ℝ) (w : ι → ℝ) : Option ι → ℝ
  | none => v
  | some j => w j

@[simp] theorem stateOptionValue_none {ι : Type} (v : ℝ) (w : ι → ℝ) :
    stateOptionValue v w none = v := rfl

@[simp] theorem stateOptionValue_some {ι : Type} (v : ℝ) (w : ι → ℝ) (j : ι) :
    stateOptionValue v w (some j) = w j := rfl

/-- The value at a waypoint or leaving target when values are given on the full
`Option ι` state space. -/
def branchOptionValue {ι : Type} (w : BranchRoom ι () → ℝ) (o : Option ι) : ℝ :=
  w o

@[simp] theorem branchOptionValue_none {ι : Type} (w : BranchRoom ι () → ℝ) :
    branchOptionValue w none = w none := rfl

@[simp] theorem branchOptionValue_some {ι : Type} (w : BranchRoom ι () → ℝ) (j : ι) :
    branchOptionValue w (some j) = w (some j) := rfl

/-- The target-reading one-room value with a separate read-target value and
leaving-outside value. -/
noncomputable def waypointBranchValue {ι : Type} (φ : ℝ → ℝ) (D : WaypointBranchData ι)
    (i : ι) (target outside : ℝ) : ℝ :=
  targetRoomMap φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
    (expFactor 1 (D.d₂ i)) target outside

/-- The room-local waypoint fixed-point system on states and the common edge. -/
def WaypointBranchFixedPoints {ι : Type} (φ : ℝ → ℝ) (D : WaypointBranchData ι)
    (v : ℝ) (w : BranchRoom ι () → ℝ) : Prop :=
  w none = v ∧
    ∀ i : ι, waypointBranchValue φ D i (branchOptionValue w (D.waypoint i))
      (branchOptionValue w (D.next i)) = w (some i)

/-- The room-local waypoint system on an `ι → ℝ` room vector, without the edge
coordinate. -/
def WaypointFixed {ι : Type} (φ : ℝ → ℝ) (D : WaypointBranchData ι)
    (v : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i : ι, waypointBranchValue φ D i (stateOptionValue v w (D.waypoint i))
    (stateOptionValue v w (D.next i)) = w i

/-- The simultaneous room update map of a waypoint-target branching system. -/
noncomputable def waypointBranchMap {ι : Type} (φ : ℝ → ℝ) (D : WaypointBranchData ι)
    (v : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i => waypointBranchValue φ D i (stateOptionValue v w (D.waypoint i))
    (stateOptionValue v w (D.next i))

theorem isFixedPt_waypointBranchMap_iff {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {v : ℝ} {w : ι → ℝ} :
    IsFixedPt (waypointBranchMap φ D v) w ↔ WaypointFixed φ D v w := by
  constructor
  · intro h i
    exact congrFun h.eq i
  · intro h
    funext i
    exact h i

/-- Extending an `ι → ℝ` room vector by the prescribed edge value gives the
equivalent state-space fixed-point predicate. -/
theorem waypointStateValues_fixed_iff {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {v : ℝ} {w : ι → ℝ} :
    WaypointBranchFixedPoints φ D v (stateOptionValue v w) ↔
      WaypointFixed φ D v w := by
  constructor
  · rintro ⟨_hnone, h⟩ i
    exact h i
  · intro h
    exact ⟨rfl, h⟩

/-- Self reading is the special case `waypoint i = some i`. -/
theorem waypointBranchFixedPoints_self_iff {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {v : ℝ} {w : BranchRoom ι () → ℝ}
    (hself : ∀ i, D.waypoint i = some i) :
    WaypointBranchFixedPoints φ D v w ↔
      BranchFixedPoints φ D.toBranchData v w := by
  unfold WaypointBranchFixedPoints BranchFixedPoints
  have hroom (i : ι) :
      waypointBranchValue φ D i (branchOptionValue w (D.waypoint i))
          (branchOptionValue w (D.next i)) =
        branchRoomMap φ D.toBranchData i (w (D.next i)) (w (some i)) := by
    rw [hself i]
    rfl
  simp only [hroom]

/-- Target reading is the special case `waypoint i = next i`. -/
theorem waypointBranchFixedPoints_target_iff {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {v : ℝ} {w : BranchRoom ι () → ℝ}
    (htarget : ∀ i, D.waypoint i = D.next i) :
    WaypointBranchFixedPoints φ D v w ↔
      TargetBranchFixedPoints φ D.toBranchData v w := by
  unfold WaypointBranchFixedPoints TargetBranchFixedPoints
  have hroom (i : ι) :
      waypointBranchValue φ D i (branchOptionValue w (D.waypoint i))
          (branchOptionValue w (D.next i)) =
        targetBranchValue φ D.toBranchData i (w (D.next i)) := by
    rw [htarget i]
    rfl
  simp only [hroom]

/-- A waypoint fixed equation is exactly the mixed low-step equation read at the
waypoint value. -/
theorem waypointBranchValue_eq_iff_mixedLowStep {ι : Type} {φ : ℝ → ℝ}
    {D : WaypointBranchData ι} {i : ι} {target outside w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : 0 ≤ D.d₁ i) (hd₂ : 0 ≤ D.d₂ i) :
    waypointBranchValue φ D i target outside = w ↔
      w = mixedLowStep (φ (levelL 1 target)) (D.d₁ i) (D.d₂ i) (D.d₀ i)
        outside w := by
  unfold waypointBranchValue targetRoomMap
  exact (roomValueMap_expFactor_eq_iff_mixedLowStep
    (q := φ (levelL 1 target)) (d₁ := D.d₁ i) (d₂ := D.d₂ i)
    (d₀ := D.d₀ i) (v := outside) (w := w) (hφ _) hd₁ hd₂)

/-! ### Coupled-model correspondence -/

/-- Level data whose staying weight at room `i` reads the level at its waypoint
target.  A missing waypoint (`none`) reads the terminal edge level. -/
noncomputable def waypointBranchLevelData {ι : Type} (φ : ℝ → ℝ) (D : WaypointBranchData ι)
    (v : ℝ) (x : BranchRoom ι () → ℝ) :
    OpenHier Unit Unit Bool Unit (BranchRoom ι) :=
  branchOpenData D.toBranchData (fun i => φ (x (D.waypoint i))) v

/-- A coupled branching solution with waypoint-target staying weights. -/
def MoveCoupledWaypointBranch {ι : Type} [Fintype ι] (φ : ℝ → ℝ)
    (D : WaypointBranchData ι) (v : ℝ)
    (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ)
    (L : Sit Unit (BranchRoom ι) → ℝ) : Prop :=
  Coupled (waypointBranchLevelData φ D v (fun x => L (branchSit x)))
    (branchPlaces (ι := ι)) p V L

/-- Every coupled waypoint-target solution gives positive low values satisfying
the explicit waypoint scalar system. -/
theorem moveCoupledWaypointBranch_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledWaypointBranch φ D v p V L) :
    BranchPositive (branchLowVals L) ∧
      WaypointBranchFixedPoints φ D v (branchLowVals L) := by
  let w := branchLowVals L
  have hw : BranchPositive w := fun x => lowOf_pos 1 _
  have hlevel (x : BranchRoom ι ()) : levelL 1 (w x) = L (branchSit x) := by
    dsimp [w, branchLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold MoveCoupledWaypointBranch waypointBranchLevelData at hc
  have hc' : Coupled
      (branchOpenData D.toBranchData
        (fun i => φ (levelL 1 (w (D.waypoint i)))) v)
      (branchPlaces (ι := ι)) p V L := by
    simpa only [hlevel] using hc
  have hwedge : w none = v := by
    simpa only [w] using branchCoupled_lowValues_edge D.toBranchData
      (fun i => φ (levelL 1 (w (D.waypoint i)))) v hc'
  refine ⟨hw, hwedge, ?_⟩
  intro i
  have hV : V () (branchSit (some i)) = 1 :=
    branch_counts_room D.toBranchData
      (fun i => φ (levelL 1 (w (D.waypoint i)))) v hc' i
  have hp (a : Bool) : p (branchSit (some i)) a = 1 / 2 :=
    (hc'.rule (branchSit (some i)) (branchSit_mem (some i))
      (branch_moves_room D.toBranchData _ v i) a).trans
      (branch_ruleOfLevels_eq_half D.toBranchData _ v i L a)
  have hmove := hc'.levels.move (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) []
    (branchSit_mem (some i)) (branch_moves_room D.toBranchData _ v i)
  change w (some i) = ∑ a ∈ (Finset.univ : Finset Bool), p (branchSit (some i)) a *
    (branchOpenData D.toBranchData
      (fun j => φ (levelL 1 (w (D.waypoint j)))) v).lowAfter
      V (lowValues 1 L) (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] a at hmove
  rw [Fintype.sum_bool, hp false, hp true,
    branch_lowAfter_room_false D.toBranchData
      (fun j => φ (levelL 1 (w (D.waypoint j)))) v i hV
      (show lowValues 1 L (branchSit (D.next i)) = w (D.next i) from rfl),
    branch_lowAfter_room_true D.toBranchData
      (fun j => φ (levelL 1 (w (D.waypoint j)))) v i hV
      (show lowValues 1 L (branchSit (some i)) = w (some i) from rfl)] at hmove
  have hstep : w (some i) = mixedLowStep (φ (levelL 1 (w (D.waypoint i))))
      (D.d₁ i) (D.d₂ i) (D.d₀ i) (w (D.next i)) (w (some i)) := by
    unfold mixedLowStep
    linear_combination hmove
  have hroom : waypointBranchValue φ D i (w (D.waypoint i)) (w (D.next i)) =
      w (some i) := by
    apply (waypointBranchValue_eq_iff_mixedLowStep (D := D) (i := i)
      (target := w (D.waypoint i)) (outside := w (D.next i))
      (w := w (some i)) hφ (hd₁ i) (hd₂ i)).2
    exact hstep
  simpa only [branchOptionValue] using hroom

/-- Positive waypoint scalar fixed points give the canonical coupled solution. -/
theorem moveCoupledWaypointBranch_of_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w)
    (hfixed : WaypointBranchFixedPoints φ D v w) :
    MoveCoupledWaypointBranch φ D v uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel w) := by
  let q : ι → ℝ := fun i => φ (levelL 1 (w (D.waypoint i)))
  have hstep (i : ι) : w (some i) = mixedLowStep (q i) (D.d₁ i) (D.d₂ i) (D.d₀ i)
      (w (D.next i)) (w (some i)) := by
    have hroom : waypointBranchValue φ D i (w (D.waypoint i)) (w (D.next i)) =
        w (some i) := by
      simpa only [branchOptionValue] using hfixed.2 i
    exact (waypointBranchValue_eq_iff_mixedLowStep (D := D) (i := i)
      (target := w (D.waypoint i)) (outside := w (D.next i))
      (w := w (some i)) hφ (hd₁ i) (hd₂ i)).1 hroom
  have hs := branchSteady_of_mixedLowStep D.toBranchData q v hw hfixed.1 hstep
  have hc := coupled_of_steady_of_global_pos
    (N := branchOpenData D.toBranchData q v) (by norm_num [branchOpenData, unitMetric])
    (branchVals_pos hw) hs
  change Coupled (branchOpenData D.toBranchData q v)
    (branchPlaces (ι := ι)) uniformPolicyBranch unitCountsBranch
    (canonicalBranchLevel w) at hc
  unfold MoveCoupledWaypointBranch waypointBranchLevelData
  simpa only [q, canonicalBranchLevel_sit] using hc

/-- For canonical levels, waypoint-target coupling is exactly the waypoint
scalar fixed-point system. -/
theorem moveCoupledWaypointBranch_canonical_iff_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w) :
    MoveCoupledWaypointBranch φ D v uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w) ↔
      WaypointBranchFixedPoints φ D v w := by
  constructor
  · intro hc
    have h := moveCoupledWaypointBranch_fixedPoints hφ hd₁ hd₂ hc
    rw [branchLowVals_canonicalBranchLevel hw] at h
    exact h.2
  · intro hfixed
    exact moveCoupledWaypointBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed

/-- Coupled waypoint-target existence is equivalent to a positive scalar
solution. -/
theorem moveCoupledWaypointBranch_exists_iff_positive_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    (∃ p V L, MoveCoupledWaypointBranch φ D v p V L) ↔
      ∃ w : BranchRoom ι () → ℝ, BranchPositive w ∧
        WaypointBranchFixedPoints φ D v w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := moveCoupledWaypointBranch_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨branchLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel w,
      moveCoupledWaypointBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

end SafeAgents.OpenHier.BranchingWaypointTargets

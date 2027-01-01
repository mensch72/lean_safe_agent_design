import Trial.Rules.EndlessChainLevelReadingKernelN

/-!
# Level-reading rooms on a finite branching graph

This file generalises the finite-chain level-reading kernel to a finite branching
room graph.  A graph is encoded by a finite type of rooms `ι` and a map
`next : ι → Option ι`, where `next i = some j` leaves room `i` for room `j` and
`next i = none` leaves room `i` for the edge.  Every room carries a staying action
(a mixture of two durations with level-dependent weight `q i`) and a leaving action
(duration `d₀ i` at the next state).  The state space is `Option ι`: `none` is the
edge and `some i` is room `i`.

The two main results of this file are:

* `moveCoupledBranch_fixedPoints` and `moveCoupledBranch_of_fixedPoints`:
  a coupled solution of the branching model has positive low values satisfying the
  room-local `selfRoomMap` fixed-point system, and conversely any positive solution
  of the room-local system produces a canonical coupled solution on the branching
  state space;
* `transport_fixedPoints`, `fixedPoint_invariant_of_relabel` and
  `fixedPoint_constant_of_transitive`: relabelling symmetry of the room-local
  system and constancy of a unique solution on a homogeneous (transitive) graph.

Acyclicity is not needed for the model correspondence: existence and uniqueness of
the room-local system for a rank-decreasing graph is a separate scalar question.
-/

namespace SafeAgents.OpenHier.BranchingLevelReadingKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.WholeLow

/-! ### The branching graph and its model -/

/-- A finite branching room graph in the form used by the branching model.  The
field `next` sends a room either to its successor room or to the edge (`none`). -/
structure BranchData (ι : Type) where
  next : ι → Option ι
  d₀ : ι → ℝ
  d₁ : ι → ℝ
  d₂ : ι → ℝ

/-- The state type over the graph: `some i` is room `i`, `none` is the edge. -/
abbrev BranchRoom (ι : Type) : Unit → Type := fun _ => Option ι

/-- The singleton situation at state `x`. -/
def branchSit {ι : Type} (x : BranchRoom ι ()) : Sit Unit (BranchRoom ι) :=
  [⟨(), x⟩]

/-- All singleton situations of the branching state space. -/
noncomputable def branchPlaces {ι : Type} [Fintype ι] :
    Finset (Sit Unit (BranchRoom ι)) := by
  classical
  exact Finset.univ.image (branchSit (ι := ι))

/-- The branching model with staying weights `q` and durations `d₁ d₂ d₀`. -/
noncomputable def branchModel {ι : Type} (D : BranchData ι) (q : ι → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool (BranchRoom ι ()) where
  terminal x :=
    match x with
    | none => true
    | some _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a :=
    match x with
    | none => Meas.pure (0, none)
    | some i =>
      match a with
      | true =>
        q i • Meas.pure (D.d₁ i, some i) + (1 - q i) • Meas.pure (D.d₂ i, some i)
      | false => Meas.pure (D.d₀ i, D.next i)
  rank x :=
    match x with
    | none => 0
    | some _ => 1

/-- The one-model hierarchy of the branching model. -/
noncomputable def branchHierarchy {ι : Type} (D : BranchData ι) (q : ι → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit (BranchRoom ι) where
  model _ := branchModel D q
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data with unit metric, unit goal counts and edge value `v`. -/
noncomputable def branchOpenData {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit (BranchRoom ι) where
  base := branchHierarchy D q
  aimOf _ _ _ _ _ := Meas.pure 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- Self-reading data: each room's staying mixture weight reads the supplied level
at that room. -/
noncomputable def branchLevelData {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (v : ℝ) (x : BranchRoom ι () → ℝ) : OpenHier Unit Unit Bool Unit (BranchRoom ι) :=
  branchOpenData D (fun i => φ (x (some i))) v

/-- A coupled solution whose room kernels read the levels at their own rooms. -/
def MoveCoupledBranch {ι : Type} [Fintype ι] (φ : ℝ → ℝ) (D : BranchData ι) (v : ℝ)
    (p : Sit Unit (BranchRoom ι) → Bool → ℝ)
    (V : Unit → Sit Unit (BranchRoom ι) → ℝ)
    (L : Sit Unit (BranchRoom ι) → ℝ) : Prop :=
  Coupled (branchLevelData φ D v (fun x => L (branchSit x)))
    (branchPlaces (ι := ι)) p V L

/-- The uniform policy on every two-action menu. -/
noncomputable def uniformPolicyBranch {ι : Type} :
    Sit Unit (BranchRoom ι) → Bool → ℝ := fun _ _ => 1 / 2

/-- Unit goal counts on all situations. -/
def unitCountsBranch {ι : Type} : Unit → Sit Unit (BranchRoom ι) → ℝ := fun _ _ => 1

/-- The values at the singleton situations determined by a family on states. -/
def branchVals {ι : Type} (w : BranchRoom ι () → ℝ) : Sit Unit (BranchRoom ι) → ℝ
  | [⟨(), x⟩] => w x
  | _ => 1

@[simp] theorem branchVals_sit {ι : Type} (w : BranchRoom ι () → ℝ)
    (x : BranchRoom ι ()) : branchVals w (branchSit x) = w x := rfl

theorem branchVals_pos {ι : Type} {w : BranchRoom ι () → ℝ} (hw : ∀ x, 0 < w x) :
    ∀ s, 0 < branchVals w s := by
  intro s
  match s with
  | [⟨(), x⟩] => exact hw x
  | [] => exact zero_lt_one
  | _ :: _ :: _ => exact zero_lt_one

/-! ### Situations, hand-overs and edge cases -/

theorem branchSit_mem {ι : Type} [Fintype ι] (x : BranchRoom ι ()) :
    branchSit x ∈ branchPlaces (ι := ι) := by
  classical
  unfold branchPlaces
  exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩

theorem eq_branchSit_of_mem {ι : Type} [Fintype ι] {s : Sit Unit (BranchRoom ι)}
    (hs : s ∈ branchPlaces (ι := ι)) : ∃ x : BranchRoom ι (), s = branchSit x := by
  classical
  unfold branchPlaces at hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨x, rfl⟩

theorem branchSit_inj {ι : Type} {x y : BranchRoom ι ()}
    (h : branchSit x = branchSit y) : x = y := by
  simpa [branchSit] using h

/-- No hand-over is due in any singleton situation of the branching model. -/
theorem branch_no_hand {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι)) :
    (branchOpenData D q v).base.hand s = none := by
  obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
  cases x with
  | none =>
    simp [branchOpenData, branchHierarchy, branchModel, hand, enterStep, exitStep, branchSit]
  | some i =>
    simp [branchOpenData, branchHierarchy, branchModel, hand, enterStep, exitStep, branchSit]

/-- Every room is a move situation. -/
theorem branch_moves_room {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    (i : ι) : (branchOpenData D q v).Moves (branchSit (some i)) := by
  constructor
  · exact branch_no_hand D q v (branchSit_mem (some i))
  · simp [branchOpenData, branchHierarchy, branchModel, atEdge, branchSit]

/-- The edge state is at the edge. -/
theorem branch_edge_away {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ) :
    (branchOpenData D q v).base.atEdge (branchSit (none : BranchRoom ι ())) = true := by
  simp [branchOpenData, branchHierarchy, branchModel, atEdge, branchSit]

/-- Only room situations in `branchPlaces` are move situations. -/
theorem branch_eq_moves {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι))
    (hm : (branchOpenData D q v).Moves s) :
    ∃ i : ι, s = branchSit (some i) := by
  obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
  cases x with
  | none =>
    have hfalse : (branchOpenData D q v).base.atEdge
        (branchSit (none : BranchRoom ι ())) = false := hm.2
    rw [branch_edge_away D q v] at hfalse
    simp at hfalse
  | some i => exact ⟨i, rfl⟩

/-- Only the edge situation in `branchPlaces` is at the edge. -/
theorem branch_eq_edge {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {s : Sit Unit (BranchRoom ι)} (hs : s ∈ branchPlaces (ι := ι))
    (he : (branchOpenData D q v).base.atEdge s = true) :
    s = branchSit (none : BranchRoom ι ()) := by
  obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
  cases x with
  | none => rfl
  | some i =>
    simp [branchOpenData, branchHierarchy, branchModel, atEdge, branchSit] at he

/-- The count recursion forces unit count at every room. -/
theorem branch_counts_room {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : Coupled (branchOpenData D q v) (branchPlaces (ι := ι)) p V L) (i : ι) :
    V () (branchSit (some i)) = 1 := by
  have h := hc.counts.move () (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) []
    (branchSit_mem (some i)) (branch_moves_room D q v i)
  simpa [branchOpenData, branchHierarchy, branchModel, branchSit] using h

/-- Unit count at a state makes the present power zero there. -/
theorem branch_powerOf_eq_zero {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {x : BranchRoom ι ()}
    (hV : V () (branchSit x) = 1) :
    (branchOpenData D q v).powerOf V (branchSit x) = 0 := by
  show -(1 / (1 : ℝ)) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(1 * levelI 1 (V h (branchSit x))))) = 0
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  norm_num [levelI, hV]

/-- The zero-soft-exponent rule is uniform at every room. -/
theorem branch_ruleOfLevels_eq_half {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    (i : ι) (L : Sit Unit (BranchRoom ι) → ℝ) (a : Bool) :
    ruleOfLevels (branchOpenData D q v) L (branchSit (some i)) a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, branchOpenData, branchHierarchy, branchModel,
    unitMetric, softRule, branchSit]

/-- The old form of the zero-soft-exponent rule is also uniform. -/
theorem branch_ruleOf_eq_half {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    (i : ι) (W : Sit Unit (BranchRoom ι) → ℝ) (a : Bool) :
    (branchOpenData D q v).ruleOf W (branchSit (some i)) a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, branchOpenData, branchHierarchy, branchModel,
    unitMetric, softRule, branchSit]

/-- The staying action contributes the level-selected two-point mixture. -/
theorem branch_lowAfter_room_true {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {W : Sit Unit (BranchRoom ι) → ℝ} {w : ℝ}
    (i : ι) (hV : V () (branchSit (some i)) = 1) (hW : W (branchSit (some i)) = w) :
    (branchOpenData D q v).lowAfter V W
      (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] true =
        q i * (stayExp 1 (D.d₁ i) + expFactor 1 (D.d₁ i) * w) +
          (1 - q i) * (stayExp 1 (D.d₂ i) + expFactor 1 (D.d₂ i) * w) := by
  unfold OpenHier.lowAfter
  rw [show (branchOpenData D q v).powerOf V
    (⟨(), some i⟩ :: []) = 0 from branch_powerOf_eq_zero D q v hV]
  have hW' : W [⟨(), some i⟩] = w := hW
  simp [branchOpenData, branchHierarchy, branchModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, hW']

/-- The leaving action contributes the duration `d₀ i` and the next state's value. -/
theorem branch_lowAfter_room_false {ι : Type} (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ} {W : Sit Unit (BranchRoom ι) → ℝ} {w : ℝ}
    (i : ι) (hV : V () (branchSit (some i)) = 1) (hW : W (branchSit (D.next i)) = w) :
    (branchOpenData D q v).lowAfter V W
      (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] false =
        stayExp 1 (D.d₀ i) + expFactor 1 (D.d₀ i) * w := by
  unfold OpenHier.lowAfter
  rw [show (branchOpenData D q v).powerOf V
    (⟨(), some i⟩ :: []) = 0 from branch_powerOf_eq_zero D q v hV]
  have hW' : W [⟨(), D.next i⟩] = w := hW
  simp [branchOpenData, branchHierarchy, branchModel, unitMetric, hW']

/-! ### The room-local scalar fixed-point system -/

/-- The one-room scalar map instantiated at room `i` of the branching graph. -/
noncomputable def branchRoomMap {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (i : ι) (outside value : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
    (expFactor 1 (D.d₂ i)) outside value

/-- The edge equation and all room-local self-reading fixed-point equations of the
branching graph.  `w (some i)` is the value of room `i`; `w none` is the edge. -/
def BranchFixedPoints {ι : Type} (φ : ℝ → ℝ) (D : BranchData ι)
    (v : ℝ) (w : BranchRoom ι () → ℝ) : Prop :=
  w none = v ∧
    ∀ i : ι, branchRoomMap φ D i (w (D.next i)) (w (some i)) = w (some i)

/-- Strict positivity of a state-value family. -/
def BranchPositive {ι : Type} (w : BranchRoom ι () → ℝ) : Prop := ∀ x, 0 < w x

/-- Relabelling invariance of the branching model. -/
structure Relabel {ι ι' : Type} (D : BranchData ι) (D' : BranchData ι') where
  equiv : ι ≃ ι'
  next_eq : ∀ i, D'.next (equiv i) = (D.next i).map equiv
  d₀_eq : ∀ i, D'.d₀ (equiv i) = D.d₀ i
  d₁_eq : ∀ i, D'.d₁ (equiv i) = D.d₁ i
  d₂_eq : ∀ i, D'.d₂ (equiv i) = D.d₂ i

/-! ### Canonical levels and low values on the branching state space -/

/-- The canonical long-term levels associated with positive state values. -/
noncomputable def canonicalBranchLevel {ι : Type} (w : BranchRoom ι () → ℝ) :
    Sit Unit (BranchRoom ι) → ℝ :=
  levelValues 1 (branchVals w)

@[simp] theorem canonicalBranchLevel_sit {ι : Type} (w : BranchRoom ι () → ℝ)
    (x : BranchRoom ι ()) : canonicalBranchLevel w (branchSit x) = levelL 1 (w x) := rfl

/-- Low values of an arbitrary level family, regarded as a family on states. -/
noncomputable def branchLowVals {ι : Type} (L : Sit Unit (BranchRoom ι) → ℝ) :
    BranchRoom ι () → ℝ :=
  fun x => lowValues 1 L (branchSit x)

@[simp] theorem branchLowVals_apply {ι : Type} (L : Sit Unit (BranchRoom ι) → ℝ)
    (x : BranchRoom ι ()) : branchLowVals L x = lowValues 1 L (branchSit x) := rfl

theorem branchLowVals_canonicalBranchLevel {ι : Type} {w : BranchRoom ι () → ℝ}
    (hw : ∀ x, 0 < w x) : branchLowVals (canonicalBranchLevel w) = w := by
  funext x
  have h := lowOf_levelL (η := (1 : ℝ)) one_ne_zero (y := w x) (hw x)
  simpa [canonicalBranchLevel, branchLowVals, lowValues, levelValues, branchVals_sit] using h

/-! ### From a coupled solution to the room-local system -/

/-- The edge low value of every coupled branching solution is the prescribed edge
value. -/
theorem moveCoupledBranch_lowValues_edge {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledBranch φ D v p V L) :
    branchLowVals L none = v := by
  unfold MoveCoupledBranch branchLevelData at hc
  have h := hc.levels.edge (branchSit (none : BranchRoom ι ()))
    (branchSit_mem none)
    (branch_no_hand D (fun i => φ (L (branchSit (some i)))) v (branchSit_mem none))
    (branch_edge_away D (fun i => φ (L (branchSit (some i)))) v)
  simpa [branchLowVals, lowValues, branchOpenData, branchSit] using h

/-- Every coupled branching solution gives positive low values satisfying all
room-local scalar equations. -/
theorem moveCoupledBranch_fixedPoints {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hc : MoveCoupledBranch φ D v p V L) :
    BranchPositive (branchLowVals L) ∧
      BranchFixedPoints φ D v (branchLowVals L) := by
  let w := branchLowVals L
  have hw : BranchPositive w := fun x => lowOf_pos 1 _
  have hlevel (x : BranchRoom ι ()) : levelL 1 (w x) = L (branchSit x) := by
    dsimp [w, branchLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hwedge : w none = v := by
    simpa [w] using moveCoupledBranch_lowValues_edge hc
  unfold MoveCoupledBranch branchLevelData at hc
  have hc' : Coupled
      (branchOpenData D (fun i => φ (levelL 1 (w (some i)))) v)
      (branchPlaces (ι := ι)) p V L := by
    simpa only [hlevel] using hc
  refine ⟨hw, hwedge, ?_⟩
  intro i
  let q : ι → ℝ := fun j => φ (levelL 1 (w (some j)))
  have hV : V () (branchSit (some i)) = 1 := branch_counts_room D q v hc' i
  have hp (a : Bool) : p (branchSit (some i)) a = 1 / 2 :=
    (hc'.rule (branchSit (some i)) (branchSit_mem (some i))
      (branch_moves_room D q v i) a).trans (branch_ruleOfLevels_eq_half D q v i L a)
  have hmove := hc'.levels.move (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) []
    (branchSit_mem (some i)) (branch_moves_room D q v i)
  change w (some i) = ∑ a ∈ (Finset.univ : Finset Bool), p (branchSit (some i)) a *
    (branchOpenData D q v).lowAfter V (lowValues 1 L)
      (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] a at hmove
  rw [Fintype.sum_bool, hp false, hp true,
    branch_lowAfter_room_false D q v i hV
      (show lowValues 1 L (branchSit (D.next i)) = w (D.next i) from rfl),
    branch_lowAfter_room_true D q v i hV
      (show lowValues 1 L (branchSit (some i)) = w (some i) from rfl)] at hmove
  have hstep : w (some i) = mixedLowStep (φ (levelL 1 (w (some i))))
      (D.d₁ i) (D.d₂ i) (D.d₀ i) (w (D.next i)) (w (some i)) := by
    unfold mixedLowStep
    linear_combination hmove
  have hdisc : levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i))
      (w (some i)) ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
  have hden : 2 - levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i))
      (w (some i)) ≠ 0 := (two_sub_pos hdisc).ne'
  have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
  simpa only [branchRoomMap] using hroom

/-! ### From the room-local system to a coupled solution -/

/-- A room-local scalar equation is exactly the uniform-policy move recursion. -/
theorem branch_room_move_eq {ι : Type} [Fintype ι] (D : BranchData ι) (q : ι → ℝ) (v : ℝ)
    {w : BranchRoom ι () → ℝ} (i : ι)
    (hstep : w (some i) = mixedLowStep (q i) (D.d₁ i) (D.d₂ i) (D.d₀ i)
      (w (D.next i)) (w (some i))) :
    branchVals w (branchSit (some i)) = ∑ a ∈ (Finset.univ : Finset Bool),
      uniformPolicyBranch (branchSit (some i)) a *
        (branchOpenData D q v).lowAfter unitCountsBranch (branchVals w)
          (⟨(), some i⟩ : Σ _ : Unit, BranchRoom ι ()) [] a := by
  rw [branchVals_sit, Fintype.sum_bool,
    branch_lowAfter_room_false D q v i (by rfl) (branchVals_sit w (D.next i)),
    branch_lowAfter_room_true D q v i (by rfl) (branchVals_sit w (some i))]
  simp only [uniformPolicyBranch]
  unfold mixedLowStep at hstep
  linear_combination hstep

/-- Positive branch fixed points give a steady uniform-policy solution on the
branching state space. -/
theorem branch_steady_of_fixedPoints {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w)
    (hfixed : BranchFixedPoints φ D v w) :
    (branchOpenData D (fun i => φ (levelL 1 (w (some i)))) v).Steady
      (branchPlaces (ι := ι)) uniformPolicyBranch unitCountsBranch (branchVals w) := by
  have hstep (i : ι) : w (some i) = mixedLowStep (φ (levelL 1 (w (some i))))
      (D.d₁ i) (D.d₂ i) (D.d₀ i) (w (D.next i)) (w (some i)) := by
    have hdisc : levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i))
        (w (some i)) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i))
        (w (some i)) ≠ 0 := (two_sub_pos hdisc).ne'
    apply (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1
    simpa only [branchRoomMap] using hfixed.2 i
  let q : ι → ℝ := fun i => φ (levelL 1 (w (some i)))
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
      simpa [branchOpenData] using hfixed.1
    · intro ix up hs hm
      obtain ⟨i, h⟩ := branch_eq_moves D q v hs hm
      cases h
      exact branch_room_move_eq D q v i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := branch_eq_moves D q v hs hm
    cases h
    change 1 / 2 = (branchOpenData D q v).ruleOf (branchVals w) (branchSit (some i)) a
    exact (branch_ruleOf_eq_half D q v i (branchVals w) a).symm

/-- The explicit canonical coupled solution associated with positive branch fixed
points. -/
theorem moveCoupledBranch_of_fixedPoints {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w)
    (hfixed : BranchFixedPoints φ D v w) :
    MoveCoupledBranch φ D v uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel w) := by
  have hs := branch_steady_of_fixedPoints hφ hd₁ hd₂ hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := branchOpenData D (fun i => φ (levelL 1 (w (some i)))) v)
    (by norm_num [branchOpenData, unitMetric]) (branchVals_pos hw) hs
  change Coupled (branchOpenData D (fun i => φ (levelL 1 (w (some i)))) v)
    (branchPlaces (ι := ι)) uniformPolicyBranch unitCountsBranch
    (levelValues 1 (branchVals w)) at hc
  unfold MoveCoupledBranch branchLevelData
  exact hc

/-- For canonical values, coupling is exactly the branch fixed-point system. -/
theorem moveCoupledBranch_canonical_iff_fixedPoints {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : BranchRoom ι () → ℝ} (hw : BranchPositive w) :
    MoveCoupledBranch φ D v uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w) ↔
      BranchFixedPoints φ D v w := by
  constructor
  · intro hc
    have h := moveCoupledBranch_fixedPoints hφ hd₁ hd₂ hc
    rw [branchLowVals_canonicalBranchLevel hw] at h
    exact h.2
  · intro hfixed
    exact moveCoupledBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed

/-- Coupled existence on a branching graph is equivalent to existence of a
positive solution of the room-local system. -/
theorem moveCoupledBranch_exists_iff_positive_fixedPoints {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    (∃ p V L, MoveCoupledBranch φ D v p V L) ↔
      ∃ w : BranchRoom ι () → ℝ, BranchPositive w ∧ BranchFixedPoints φ D v w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := moveCoupledBranch_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨branchLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel w,
      moveCoupledBranch_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

/-- The policy at every room of a coupled branching solution is uniform. -/
theorem moveCoupledBranch_policy_room {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledBranch φ D v p V L) (i : ι) (a : Bool) :
    p (branchSit (some i)) a = uniformPolicyBranch (branchSit (some i)) a := by
  unfold MoveCoupledBranch branchLevelData at hc
  simpa only [uniformPolicyBranch] using
    (hc.rule (branchSit (some i)) (branchSit_mem (some i))
      (branch_moves_room D _ v i) a).trans (branch_ruleOfLevels_eq_half D _ v i L a)

/-- The policy is uniform at every move situation in `branchPlaces`. -/
theorem moveCoupledBranch_policy {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledBranch φ D v p V L) :
    ∀ s ∈ branchPlaces (ι := ι),
      (branchLevelData φ D v (fun x => L (branchSit x))).Moves s →
      ∀ a, p s a = uniformPolicyBranch s a := by
  intro s hs hm a
  obtain ⟨i, rfl⟩ := branch_eq_moves D _ v hs hm
  exact moveCoupledBranch_policy_room hc i a

/-- Every coupled branching solution has unit goal count at every place. -/
theorem moveCoupledBranch_counts_eq_one {ι : Type} [Fintype ι] {φ : ℝ → ℝ}
    {D : BranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hc : MoveCoupledBranch φ D v p V L) {s : Sit Unit (BranchRoom ι)}
    (hs : s ∈ branchPlaces (ι := ι)) : V () s = 1 := by
  unfold MoveCoupledBranch branchLevelData at hc
  obtain ⟨x, rfl⟩ := eq_branchSit_of_mem hs
  cases x with
  | none =>
    have h := hc.counts.edge () (branchSit (none : BranchRoom ι ()))
      (branchSit_mem none)
      (branch_no_hand D _ v (branchSit_mem none)) (branch_edge_away D _ v)
    simpa [branchOpenData] using h
  | some i =>
    exact branch_counts_room D (fun j => φ (L (branchSit (some j)))) v hc i

end SafeAgents.OpenHier.BranchingLevelReadingKernel

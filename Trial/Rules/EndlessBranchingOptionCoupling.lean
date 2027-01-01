import Trial.Rules.EndlessLevelReadingKernel

/-!
# Level-reading rooms on a finite branching graph

Rooms are indexed by `ι`; the state type is `Option ι`, with `some i` the room
`i` and `none` the common edge.  A leaving action at `i` lands at `next i`.
Several rooms may have the same successor, so this includes stars, forests and
acyclic DAGs.  No acyclicity hypothesis is needed for the equivalence between
coupled solutions and the room-local scalar system.
-/

namespace SafeAgents.OpenHier.BranchingOptionCoupling

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.WholeLow

/-- A room graph oriented towards its successors.  `none` is the terminal edge. -/
structure RoomGraph (ι : Type) where
  next : ι → Option ι

/-- The state type: rooms and one common edge. -/
abbrev Room (ι : Type) : Unit → Type := fun _ => Option ι

/-- The singleton situation at a room or at the edge. -/
def sit {ι : Type} (x : Option ι) : Sit Unit (Room ι) := [⟨(), x⟩]

/-- The situations retained by the coupled model. -/
noncomputable def places (ι : Type) [Fintype ι] : Finset (Sit Unit (Room ι)) := by
  classical
  exact Finset.univ.image sit

/-- Values on situations determined by room values and the edge value. -/
def branchingVals {ι : Type} (v : ℝ) (w : ι → ℝ) : Sit Unit (Room ι) → ℝ
  | [⟨(), some i⟩] => w i
  | [⟨(), none⟩] => v
  | _ => 1

@[simp] theorem branchingVals_room {ι : Type} (v : ℝ) (w : ι → ℝ) (i : ι) :
    branchingVals v w (sit (some i)) = w i := rfl

@[simp] theorem branchingVals_edge {ι : Type} (v : ℝ) (w : ι → ℝ) :
    branchingVals v w (sit (none : Option ι)) = v := rfl

theorem branchingVals_pos {ι : Type} {v : ℝ} {w : ι → ℝ}
    (hv : 0 < v) (hw : ∀ i, 0 < w i) : ∀ s, 0 < branchingVals v w s := by
  intro s
  match s with
  | [⟨(), some i⟩] => exact hw i
  | [⟨(), none⟩] => exact hv
  | [] => simp [branchingVals]
  | _ :: _ :: _ => simp [branchingVals]

/-- Canonical levels associated with positive room and edge values. -/
noncomputable def canonicalBranchingLevel {ι : Type} (v : ℝ) (w : ι → ℝ) :
    Sit Unit (Room ι) → ℝ :=
  levelValues 1 (branchingVals v w)

@[simp] theorem canonicalBranchingLevel_room {ι : Type} (v : ℝ) (w : ι → ℝ) (i : ι) :
    canonicalBranchingLevel v w (sit (some i)) = levelL 1 (w i) := rfl

@[simp] theorem canonicalBranchingLevel_edge {ι : Type} (v : ℝ) (w : ι → ℝ) :
    canonicalBranchingLevel v w (sit (none : Option ι)) = levelL 1 v := rfl

/-- The room-indexed low values of an arbitrary level family. -/
noncomputable def roomLowVals {ι : Type} (L : Sit Unit (Room ι) → ℝ) : ι → ℝ :=
  fun i => lowValues 1 L (sit (some i))

theorem lowValues_canonicalBranchingLevel {ι : Type} {v : ℝ} {w : ι → ℝ}
    (hv : 0 < v) (hw : ∀ i, 0 < w i) :
    lowValues 1 (canonicalBranchingLevel v w) = branchingVals v w := by
  funext s
  exact lowOf_levelL one_ne_zero (branchingVals_pos hv hw s)

@[simp] theorem roomLowVals_canonicalBranchingLevel {ι : Type} {v : ℝ} {w : ι → ℝ}
    (hv : 0 < v) (hw : ∀ i, 0 < w i) : roomLowVals (canonicalBranchingLevel v w) = w := by
  funext i
  exact (congrFun (lowValues_canonicalBranchingLevel hv hw) (sit (some i))).trans
    (branchingVals_room v w i)

/-- The value seen by the leaving action: a successor room, or the edge value. -/
def outside {ι : Type} (g : RoomGraph ι) (v : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  match g.next i with
  | some j => w j
  | none => v

/-- The room-local scalar fixed-point system on a branching graph. -/
noncomputable def BranchingFixedPoints {ι : Type} (g : RoomGraph ι) (φ : ℝ → ℝ)
    (e₀ e₁ e₂ : ι → ℝ) (v : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside g v w i) (w i) = w i

/-- The duration-parameterised scalar system used by the coupled model. -/
noncomputable def DurationFixedPoints {ι : Type} (g : RoomGraph ι) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : ι → ℝ) (v : ℝ) (w : ι → ℝ) : Prop :=
  BranchingFixedPoints g φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) v w

/-- The branching model with room weights `q` and durations `d₁ d₂ d₀`. -/
noncomputable def branchingModel {ι : Type} (g : RoomGraph ι)
    (q d₁ d₂ d₀ : ι → ℝ) : WayModel ℝ ℝ Unit Unit Bool (Option ι) where
  terminal x := match x with
    | some _ => false
    | none => true
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := match x, a with
    | some i, true => q i • Meas.pure (d₁ i, some i) +
        (1 - q i) • Meas.pure (d₂ i, some i)
    | some i, false => Meas.pure (d₀ i, g.next i)
    | none, _ => Meas.pure (0, none)
  rank x := match x with
    | some _ => 1
    | none => 0

/-- The one-model hierarchy of the branching graph. -/
noncomputable def branchingHierarchy {ι : Type} (g : RoomGraph ι)
    (q d₁ d₂ d₀ : ι → ℝ) : Hierarchy ℝ ℝ Unit Unit Bool Unit (Room ι) where
  model _ := branchingModel g q d₁ d₂ d₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data with unit metric and edge value `v`. -/
noncomputable def branchingData {ι : Type} (g : RoomGraph ι)
    (q d₁ d₂ d₀ : ι → ℝ) (v : ℝ) : OpenHier Unit Unit Bool Unit (Room ι) where
  base := branchingHierarchy g q d₁ d₂ d₀
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- Each room's staying mixture weight reads the level at that room. -/
noncomputable def branchingLevelData {ι : Type} (g : RoomGraph ι) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : ι → ℝ) (v : ℝ) (x : Option ι → ℝ) :
    OpenHier Unit Unit Bool Unit (Room ι) :=
  branchingData g (fun i => φ (x (some i))) d₁ d₂ d₀ v

/-- A coupled solution whose room kernels read their own room levels. -/
def MoveCoupledBranching {ι : Type} [Fintype ι] (g : RoomGraph ι) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : ι → ℝ) (v : ℝ) (p : Sit Unit (Room ι) → Bool → ℝ)
    (V : Unit → Sit Unit (Room ι) → ℝ) (L : Sit Unit (Room ι) → ℝ) : Prop :=
  Coupled (branchingLevelData g φ d₁ d₂ d₀ v (fun x => L (sit x))) (places ι) p V L

/-- The uniform policy on every two-action menu. -/
noncomputable def uniformPolicy {ι : Type} : Sit Unit (Room ι) → Bool → ℝ :=
  fun _ _ => 1 / 2

/-- Unit goal counts on all situations. -/
def unitCounts {ι : Type} : Unit → Sit Unit (Room ι) → ℝ := fun _ _ => 1

/-! ### Situations and finite-model equations -/

theorem sit_mem {ι : Type} [Fintype ι] (x : Option ι) : sit x ∈ places ι := by
  classical
  exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩

theorem eq_sit_of_mem {ι : Type} [Fintype ι] {s : Sit Unit (Room ι)}
    (hs : s ∈ places ι) : ∃ x : Option ι, s = sit x := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.mem_image.1 hs
  exact ⟨x, hx.symm⟩

theorem sit_inj {ι : Type} {x y : Option ι} (h : sit x = sit y) : x = y := by
  simpa [sit] using h

section FiniteModelLemmas

variable {ι : Type} [Fintype ι] {g : RoomGraph ι} {q d₁ d₂ d₀ : ι → ℝ} {v : ℝ}

/-- No hand-over is due in any singleton situation. -/
theorem branching_no_hand {s : Sit Unit (Room ι)} (hs : s ∈ places ι) :
    (branchingData g q d₁ d₂ d₀ v).base.hand s = none := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  cases x <;>
    simp [branchingData, branchingHierarchy, branchingModel, hand, enterStep, exitStep, sit]

/-- Every room is a move situation. -/
theorem branching_moves_room (i : ι) :
    (branchingData g q d₁ d₂ d₀ v).Moves (sit (some i)) := by
  constructor
  · exact branching_no_hand (sit_mem (some i))
  · simp [branchingData, branchingHierarchy, branchingModel, atEdge, sit]

omit [Fintype ι] in
/-- The `none` state is the edge. -/
theorem branching_edge_none :
    (branchingData g q d₁ d₂ d₀ v).base.atEdge (sit (none : Option ι)) = true := by
  simp [branchingData, branchingHierarchy, branchingModel, atEdge, sit]

/-- Only room situations in `places` are move situations. -/
theorem branching_eq_moves {s : Sit Unit (Room ι)} (hs : s ∈ places ι)
    (hm : (branchingData g q d₁ d₂ d₀ v).Moves s) : ∃ i : ι, s = sit (some i) := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  cases x with
  | none =>
      have he : (branchingData g q d₁ d₂ d₀ v).base.atEdge
          (sit (none : Option ι)) = true := branching_edge_none
      exact absurd (he.symm.trans hm.2) (by simp)
  | some i => exact ⟨i, rfl⟩

/-- Only the `none` situation in `places` is at the edge. -/
theorem branching_eq_edge {s : Sit Unit (Room ι)} (hs : s ∈ places ι)
    (he : (branchingData g q d₁ d₂ d₀ v).base.atEdge s = true) :
    s = sit (none : Option ι) := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  cases x with
  | none => rfl
  | some i =>
      have hm : (branchingData g q d₁ d₂ d₀ v).Moves (sit (some i)) :=
        branching_moves_room i
      exact absurd (hm.2.symm.trans he) (by simp)

/-- The count recursion forces unit count at every room. -/
theorem branching_counts_room {p : Sit Unit (Room ι) → Bool → ℝ}
    {V : Unit → Sit Unit (Room ι) → ℝ} {L : Sit Unit (Room ι) → ℝ}
    (hc : Coupled (branchingData g q d₁ d₂ d₀ v) (places ι) p V L) (i : ι) :
    V () (sit (some i)) = 1 := by
  have h := hc.counts.move () (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) []
    (sit_mem (some i)) (branching_moves_room i)
  simpa [branchingData, branchingHierarchy, branchingModel, sit] using h

omit [Fintype ι] in
/-- Unit count at a state makes the present power zero there. -/
theorem branching_powerOf_eq_zero {V : Unit → Sit Unit (Room ι) → ℝ}
    {x : Option ι} (hV : V () (sit x) = 1) :
    (branchingData g q d₁ d₂ d₀ v).powerOf V (sit x) = 0 := by
  show -(1 / (1 : ℝ)) * Real.logb 2 (∑ _h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(1 * levelI 1 (V _h (sit x))))) = 0
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  norm_num [levelI, hV]

omit [Fintype ι] in
/-- The zero-soft-exponent rule is uniform at every room. -/
theorem branching_ruleOfLevels_eq_half (i : ι)
    (L : Sit Unit (Room ι) → ℝ) (a : Bool) :
    ruleOfLevels (branchingData g q d₁ d₂ d₀ v) L (sit (some i)) a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, branchingData, branchingHierarchy,
    branchingModel, unitMetric, softRule, sit]

omit [Fintype ι] in
/-- The old form of the zero-soft-exponent rule is also uniform. -/
theorem branching_ruleOf_eq_half (i : ι) (W : Sit Unit (Room ι) → ℝ) (a : Bool) :
    (branchingData g q d₁ d₂ d₀ v).ruleOf W (sit (some i)) a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, branchingData, branchingHierarchy,
    branchingModel, unitMetric, softRule, sit]

omit [Fintype ι] in
/-- The staying action contributes the level-selected two-point mixture. -/
theorem branching_lowAfter_room_true {V : Unit → Sit Unit (Room ι) → ℝ}
    {W : Sit Unit (Room ι) → ℝ} {w : ℝ} (i : ι)
    (hV : V () (sit (some i)) = 1) (hW : W (sit (some i)) = w) :
    (branchingData g q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) [] true =
        q i * (stayExp 1 (d₁ i) + expFactor 1 (d₁ i) * w) +
          (1 - q i) * (stayExp 1 (d₂ i) + expFactor 1 (d₂ i) * w) := by
  unfold OpenHier.lowAfter
  rw [show (branchingData g q d₁ d₂ d₀ v).powerOf V
    (⟨(), some i⟩ :: []) = 0 from branching_powerOf_eq_zero hV]
  have hW' : W [⟨(), some i⟩] = w := hW
  simp [branchingData, branchingHierarchy, branchingModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, hW']

omit [Fintype ι] in
/-- The leaving action contributes duration `d₀ i` and the successor/edge value. -/
theorem branching_lowAfter_room_false {V : Unit → Sit Unit (Room ι) → ℝ}
    {W : Sit Unit (Room ι) → ℝ} {w : ℝ} (i : ι)
    (hV : V () (sit (some i)) = 1) (hW : W (sit (g.next i)) = w) :
    (branchingData g q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) [] false =
        stayExp 1 (d₀ i) + expFactor 1 (d₀ i) * w := by
  unfold OpenHier.lowAfter
  rw [show (branchingData g q d₁ d₂ d₀ v).powerOf V
    (⟨(), some i⟩ :: []) = 0 from branching_powerOf_eq_zero hV]
  have hW' : W [⟨(), g.next i⟩] = w := hW
  simp [branchingData, branchingHierarchy, branchingModel, unitMetric,
    hW']

end FiniteModelLemmas

/-! ### From coupled solutions to room-local fixed points -/

@[simp] theorem branchingVals_next {ι : Type} (g : RoomGraph ι) (v : ℝ)
    (w : ι → ℝ) (i : ι) :
    branchingVals v w (sit (g.next i)) = outside g v w i := by
  unfold outside
  cases h : g.next i with
  | none => rfl
  | some j => rfl

section ScalarBridge

variable {ι : Type} [Fintype ι] {g : RoomGraph ι} {φ : ℝ → ℝ}
  {d₁ d₂ d₀ : ι → ℝ} {v : ℝ}

/-- The edge low value of every coupled branching model is the prescribed value. -/
theorem moveCoupledBranching_lowValues_edge
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    lowValues 1 L (sit (none : Option ι)) = v := by
  unfold MoveCoupledBranching branchingLevelData at hc
  have h := hc.levels.edge (sit (none : Option ι)) (sit_mem none)
    (branching_no_hand (sit_mem none)) branching_edge_none
  simpa [lowValues, branchingData] using h

/-- Every coupled branching solution gives positive room-local scalar fixed points. -/
theorem moveCoupledBranching_fixedPoints
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    (∀ i, 0 < roomLowVals L i) ∧ DurationFixedPoints g φ d₁ d₂ d₀ v (roomLowVals L) := by
  let w := roomLowVals L
  have hw : ∀ i, 0 < w i := fun i => lowOf_pos 1 _
  have hlevel (i : ι) : levelL 1 (w i) = L (sit (some i)) := by
    dsimp [w, roomLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold MoveCoupledBranching branchingLevelData at hc
  have hc' : Coupled
      (branchingData g (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
      (places ι) p V L := by
    simpa only [hlevel] using hc
  have hwedge : lowValues 1 L (sit (none : Option ι)) = v := by
    have h := hc'.levels.edge (sit (none : Option ι)) (sit_mem none)
      (branching_no_hand (sit_mem none)) branching_edge_none
    simpa [lowValues, branchingData] using h
  have hfixed : DurationFixedPoints g φ d₁ d₂ d₀ v w := by
    intro i
    have hV : V () (sit (some i)) = 1 := branching_counts_room hc' i
    have hp (a : Bool) : p (sit (some i)) a = 1 / 2 :=
      (hc'.rule (sit (some i)) (sit_mem (some i)) (branching_moves_room i) a).trans
        (branching_ruleOfLevels_eq_half i L a)
    have hOut : lowValues 1 L (sit (g.next i)) = outside g v w i := by
      unfold outside
      cases hnext : g.next i with
      | none => simpa using hwedge
      | some j => rfl
    have hmove := hc'.levels.move (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) []
      (sit_mem (some i)) (branching_moves_room i)
    change w i = ∑ a ∈ (Finset.univ : Finset Bool), p (sit (some i)) a *
      (branchingData g (fun j => φ (levelL 1 (w j))) d₁ d₂ d₀ v).lowAfter
        V (lowValues 1 L) (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) [] a at hmove
    rw [Fintype.sum_bool, hp false, hp true,
      branching_lowAfter_room_false i hV hOut,
      branching_lowAfter_room_true i hV (show lowValues 1 L (sit (some i)) = w i from rfl)] at hmove
    have hstep : w i = mixedLowStep (φ (levelL 1 (w i)))
        (d₁ i) (d₂ i) (d₀ i) (outside g v w i) (w i) := by
      unfold mixedLowStep
      linear_combination hmove
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
    simpa only [DurationFixedPoints, BranchingFixedPoints] using hroom
  exact ⟨hw, hfixed⟩

/-- The policy at every room of a coupled branching model is uniform. -/
theorem moveCoupledBranching_policy_room
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) (i : ι) (a : Bool) :
    p (sit (some i)) a = uniformPolicy (sit (some i)) a := by
  unfold MoveCoupledBranching branchingLevelData at hc
  simpa only [uniformPolicy] using
    (hc.rule (sit (some i)) (sit_mem (some i)) (branching_moves_room i) a).trans
      (branching_ruleOfLevels_eq_half i L a)

/-- The policy is uniform at every move situation in `places`. -/
theorem moveCoupledBranching_policy
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    ∀ s ∈ places ι, (branchingLevelData g φ d₁ d₂ d₀ v (fun x => L (sit x))).Moves s →
      ∀ a, p s a = uniformPolicy s a := by
  intro s hs hm a
  obtain ⟨i, rfl⟩ := branching_eq_moves hs hm
  exact moveCoupledBranching_policy_room hc i a

end ScalarBridge

/-! ### From room-local fixed points to a coupled branching solution -/

section CoupledConstruction

variable {ι : Type} [Fintype ι] {g : RoomGraph ι} {φ : ℝ → ℝ}
  {d₁ d₂ d₀ : ι → ℝ} {v : ℝ}

omit [Fintype ι] in
/-- A scalar room equation is exactly the uniform-policy move recursion. -/
theorem branching_room_move_eq {q : ι → ℝ} {w : ι → ℝ} (i : ι)
    (hstep : w i = mixedLowStep (q i) (d₁ i) (d₂ i) (d₀ i)
      (outside g v w i) (w i)) :
    branchingVals v w (sit (some i)) = ∑ a ∈ (Finset.univ : Finset Bool),
      uniformPolicy (sit (some i)) a *
        (branchingData g q d₁ d₂ d₀ v).lowAfter unitCounts (branchingVals v w)
          (⟨(), some i⟩ : Σ _ : Unit, Room ι ()) [] a := by
  rw [branchingVals_room, Fintype.sum_bool,
    branching_lowAfter_room_false i (by rfl) (branchingVals_next g v w i),
    branching_lowAfter_room_true i (by rfl) (branchingVals_room v w i)]
  simp only [uniformPolicy]
  unfold mixedLowStep at hstep
  linear_combination hstep

/-- Positive room-local fixed points give a steady uniform-policy branching model. -/
theorem branching_steady_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hfixed : DurationFixedPoints g φ d₁ d₂ d₀ v w) :
    (branchingData g (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v).Steady
      (places ι) uniformPolicy unitCounts (branchingVals v w) := by
  have hstep (i : ι) : w i = mixedLowStep (φ (levelL 1 (w i)))
      (d₁ i) (d₂ i) (d₀ i) (outside g v w i) (w i) := by
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    apply (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1
    simpa only [DurationFixedPoints, BranchingFixedPoints] using hfixed i
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro goal s hs
      exact le_rfl
    · intro goal s hs μ hμ
      rw [branching_no_hand hs] at hμ
      simp at hμ
    · intro goal s hs hn he
      rw [branching_eq_edge hs he]
      rfl
    · intro goal ix up hs hm
      obtain ⟨i, h⟩ := branching_eq_moves hs hm
      cases h
      simp [unitCounts, branchingData, branchingHierarchy, branchingModel]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
      cases x with
      | none => exact hv
      | some i => exact hw i
    · intro s hs μ hμ
      rw [branching_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      rw [branching_eq_edge hs he, branchingVals_edge]
      rfl
    · intro ix up hs hm
      obtain ⟨i, h⟩ := branching_eq_moves hs hm
      cases h
      exact branching_room_move_eq i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := branching_eq_moves hs hm
    cases h
    change 1 / 2 = (branchingData g (fun j => φ (levelL 1 (w j)))
      d₁ d₂ d₀ v).ruleOf (branchingVals v w) (sit (some i)) a
    exact (branching_ruleOf_eq_half i (branchingVals v w) a).symm

/-- The explicit canonical coupled branching solution associated with scalar fixed points. -/
theorem moveCoupledBranching_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hfixed : DurationFixedPoints g φ d₁ d₂ d₀ v w) :
    MoveCoupledBranching g φ d₁ d₂ d₀ v uniformPolicy unitCounts
      (canonicalBranchingLevel v w) := by
  have hs := branching_steady_of_fixedPoints hφ hd₁ hd₂ hv hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := branchingData g (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
    (by norm_num [branchingData, unitMetric]) (branchingVals_pos hv hw) hs
  change Coupled (branchingData g (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
    (places ι) uniformPolicy unitCounts (levelValues 1 (branchingVals v w)) at hc
  exact hc

/-- For canonical values, coupling is exactly the room-local scalar system. -/
theorem moveCoupledBranching_canonical_iff_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    MoveCoupledBranching g φ d₁ d₂ d₀ v uniformPolicy unitCounts
        (canonicalBranchingLevel v w) ↔
      DurationFixedPoints g φ d₁ d₂ d₀ v w := by
  constructor
  · intro hc
    have h := moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc
    rw [roomLowVals_canonicalBranchingLevel hv hw] at h
    exact h.2
  · intro hfixed
    exact moveCoupledBranching_of_fixedPoints hφ hd₁ hd₂ hv hw hfixed

/-- Coupled existence is equivalent to a positive room-local scalar solution. -/
theorem moveCoupledBranching_exists_iff_positive_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v) :
    (∃ p V L, MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ DurationFixedPoints g φ d₁ d₂ d₀ v w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨roomLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨uniformPolicy, unitCounts, canonicalBranchingLevel v w,
      moveCoupledBranching_of_fixedPoints hφ hd₁ hd₂ hv hw hfixed⟩

end CoupledConstruction

end SafeAgents.OpenHier.BranchingOptionCoupling

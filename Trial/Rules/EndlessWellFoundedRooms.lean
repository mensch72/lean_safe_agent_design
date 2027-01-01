import Trial.Rules.EndlessBranchingRankedRooms

/-!
# Level-reading rooms on well-founded branching forests

The ranked-room layer construction needs no finiteness assumption, but a global
solution on a graph of unbounded rank does.  Here we define the values directly
by well-founded recursion on `RoomGraph.rank`.  At each room the recursive step
chooses a scalar fixed point whose outside value is the already defined value of
the unique successor, or the terminal edge value.
-/

namespace SafeAgents.OpenHier.WellFoundedBranchingRooms

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingRankedRooms

variable {ι : Type*}

/-- The outside value computed from a total extension of the lower-rank values. -/
def outsideBelow (G : RoomGraph ι) (v : ℝ) (i : ι) (w : ι → ℝ) : ℝ :=
  match G.next i with
  | none => v
  | some j => w j

/-- A chosen scalar room value.  The default makes this total even when the
supplied outside value is not positive; the recursive proof only uses the
positive branch. -/
noncomputable def chosenRoomValue (_G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (_hv : 0 < v) (i : ι) (z : ℝ) : ℝ :=
  if hz : 0 < z then
    Classical.choose (selfRoomMap_exists_fixedPoint (φ := φ)
      (e₀ := D.e₀ i) (e₁ := D.e₁ i) (e₂ := D.e₂ i) (v := z)
      hφc hφ hz (D.e₀_pos i) (D.e₀_le_one i)
      (D.e₁_pos i) (D.e₁_le_one i) (D.e₂_pos i) (D.e₂_le_one i))
  else v

/-- Specification of the positive branch of `chosenRoomValue`. -/
theorem chosenRoomValue_spec (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) {z : ℝ} (hz : 0 < z) :
    chosenRoomValue G hφc hφ D hv i z ∈ Icc (min 1 z) (max 1 z) ∧
      IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z)
        (chosenRoomValue G hφc hφ D hv i z) := by
  unfold chosenRoomValue
  rw [dite_eq_left hz]
  exact Classical.choose_spec (selfRoomMap_exists_fixedPoint (φ := φ)
    (e₀ := D.e₀ i) (e₁ := D.e₁ i) (e₂ := D.e₂ i) (v := z)
    hφc hφ hz (D.e₀_pos i) (D.e₀_le_one i)
    (D.e₁_pos i) (D.e₁_le_one i) (D.e₂_pos i) (D.e₂_le_one i))

/-- One step of the rank recursion. -/
noncomputable def roomStep (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι)
    (w : ∀ j, G.rank j < G.rank i → ℝ) : ℝ :=
  chosenRoomValue G hφc hφ D hv i (outsideBelow G v i (fun j =>
    if h : G.rank j < G.rank i then w j h else v))

/-- The canonical chosen room values on an arbitrary ranked branching graph. -/
noncomputable def wellFoundedRoomValue (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) : ι → ℝ :=
  (measure G.rank).wf.fix (roomStep G hφc hφ D hv)

/-- The defining equation of the well-founded room recursion. -/
theorem wellFoundedRoomValue_eq (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    wellFoundedRoomValue G hφc hφ D hv i =
      chosenRoomValue G hφc hφ D hv i
        (outsideBelow G v i (fun j =>
          if _h : G.rank j < G.rank i then wellFoundedRoomValue G hφc hφ D hv j else v)) := by
  exact (measure G.rank).wf.fix_eq (roomStep G hφc hφ D hv) i

/-- On the recursive values, `outsideBelow` is the ordinary room `outside`. -/
theorem outsideBelow_wellFoundedRoomValue (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    outsideBelow G v i (fun j =>
      if _h : G.rank j < G.rank i then wellFoundedRoomValue G hφc hφ D hv j else v) =
      outside G v (wellFoundedRoomValue G hφc hφ D hv) i := by
  cases h : G.next i with
  | none => simp [outsideBelow, outside, h]
  | some j =>
      have hj := G.rank_next_lt i j h
      simp [outsideBelow, outside, h, hj]

/-- The recursive equation with the ordinary `outside` expression. -/
theorem wellFoundedRoomValue_eq_outside (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    wellFoundedRoomValue G hφc hφ D hv i =
      chosenRoomValue G hφc hφ D hv i
        (outside G v (wellFoundedRoomValue G hφc hφ D hv) i) := by
  rw [wellFoundedRoomValue_eq, outsideBelow_wellFoundedRoomValue]

/-- Every recursively constructed value is positive, lies in the terminal
interval, and satisfies its room-local equation. -/
theorem wellFoundedRoomValue_spec (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    0 < wellFoundedRoomValue G hφc hφ D hv i ∧
      wellFoundedRoomValue G hφc hφ D hv i ∈ Icc (min 1 v) (max 1 v) ∧
      RoomFixed G φ D v (wellFoundedRoomValue G hφc hφ D hv) i := by
  let w := wellFoundedRoomValue G hφc hφ D hv
  change 0 < w i ∧ w i ∈ Icc (min 1 v) (max 1 v) ∧ RoomFixed G φ D v w i
  have key : ∀ n : ℕ, ∀ j : ι, G.rank j = n →
      0 < w j ∧ w j ∈ Icc (min 1 v) (max 1 v) ∧ RoomFixed G φ D v w j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        have hout : outside G v w j ∈ Icc (min 1 v) (max 1 v) := by
          cases hnext : G.next j with
          | none => simp [outside, hnext]
          | some k =>
              have hlt : G.rank k < n := by
                have h := G.rank_next_lt j k hnext
                omega
              have hk := ih (G.rank k) hlt k rfl
              simpa [outside, hnext] using hk.2.1
        have hz : 0 < outside G v w j := pos_of_mem_roomInterval hv hout
        have hc := chosenRoomValue_spec G hφc hφ D hv j hz
        have hmem : chosenRoomValue G hφc hφ D hv j (outside G v w j) ∈
            Icc (min 1 v) (max 1 v) := roomInterval_subset hout hc.1
        have heq : w j = chosenRoomValue G hφc hφ D hv j (outside G v w j) := by
          simpa [w] using wellFoundedRoomValue_eq_outside G hφc hφ D hv j
        refine ⟨?_, ?_, ?_⟩
        · rw [heq]
          exact pos_of_mem_roomInterval hv hmem
        · rw [heq]
          exact hmem
        · change IsFixedPt
            (selfRoomMap φ (D.e₀ j) (D.e₁ j) (D.e₂ j) (outside G v w j)) (w j)
          rw [heq]
          exact hc.2
  exact key (G.rank i) i rfl

/-- **Global existence without finiteness or a bounded-rank assumption.** -/
theorem exists_wellFoundedRoomSolution (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧ ∀ i, RoomFixed G φ D v w i := by
  let w := wellFoundedRoomValue G hφc hφ D hv
  refine ⟨w, ?_, ?_, ?_⟩ <;> intro i
  · exact (wellFoundedRoomValue_spec G hφc hφ D hv i).1
  · exact (wellFoundedRoomValue_spec G hφc hφ D hv i).2.1
  · exact (wellFoundedRoomValue_spec G hφc hφ D hv i).2.2

/-- The constructed solution is unique among positive solutions when the
room-local maps are contractions.  The underlying rank induction is
`roomFixedPoints_unique_of_contractionOn`. -/
theorem wellFoundedRoomValue_unique_of_contractionOn (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : ι) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x)
        (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z y) ≤ K * dist x y)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hfixed : ∀ i, RoomFixed G φ D v w i) :
    w = wellFoundedRoomValue G hφc hφ D hv :=
  roomFixedPoints_unique_of_contractionOn G hK0 hK1 hcontract hw
    (fun i => (wellFoundedRoomValue_spec G hφc hφ D hv i).1) hfixed
    (fun i => (wellFoundedRoomValue_spec G hφc hφ D hv i).2.2)

/-- The constructed solution is unique among positive solutions when
`x - selfRoomMap … x` is strictly monotone at every room. -/
theorem wellFoundedRoomValue_unique_of_strictMono_sub (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v)
    (hmono : ∀ (i : ι) (z : ℝ),
      StrictMonoOn (fun x => x - selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x) (Ioi 0))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hfixed : ∀ i, RoomFixed G φ D v w i) :
    w = wellFoundedRoomValue G hφc hφ D hv :=
  roomFixedPoints_unique_of_strictMono_sub G hmono hw
    (fun i => (wellFoundedRoomValue_spec G hφc hφ D hv i).1) hfixed
    (fun i => (wellFoundedRoomValue_spec G hφc hφ D hv i).2.2)

/-! ### The infinite full binary forest on Boolean words -/

/-- Parent of a Boolean word: delete its first letter.  The empty word is the
terminal root; every other node has the two children `false :: l` and
`true :: l`. -/
def binaryNext : List Bool → Option (List Bool)
  | [] => none
  | _ :: l => some l

/-- The infinite full binary tree, oriented from each node towards its parent. -/
def binaryRoomGraph : RoomGraph (List Bool) where
  next := binaryNext
  rank := List.length
  rank_next_lt := by
    intro i j hij
    cases i with
    | nil => simp [binaryNext] at hij
    | cons b l =>
        have hlj : l = j := by simpa [binaryNext] using hij
        subst j
        simp

/-- Exact distance to the terminal root. -/
def binaryRoomDepth (l : List Bool) : ℕ := l.length + 1

/-- Boolean-word length plus one is an exact room-depth witness. -/
theorem binaryRoomDepth_isDepth : RoomDepth binaryRoomGraph binaryRoomDepth := by
  refine ⟨?_, ?_⟩
  · intro i hi
    change binaryNext i = none at hi
    cases i with
    | nil => rfl
    | cons b l => simp [binaryNext] at hi
  · intro i j hij
    change binaryNext i = some j at hij
    cases i with
    | nil => simp [binaryNext] at hij
    | cons b l =>
        have hlj : l = j := by simpa [binaryNext] using hij
        subst j
        simp [binaryRoomDepth]

/-- Global room existence on the infinite Boolean-word tree. -/
theorem exists_binaryRoomSolution {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts (List Bool)) {v : ℝ} (hv : 0 < v) :
    ∃ w : List Bool → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed binaryRoomGraph φ D v w i :=
  exists_wellFoundedRoomSolution binaryRoomGraph hφc hφ D hv

/-- The explicit uniform solution on the infinite Boolean-word tree. -/
theorem binaryUniformRoomFixed {q δ v : ℝ} (hδ : δ ≤ 1) :
    UniformRoomFixed binaryRoomGraph q δ v
      (branchingLadderValue δ v binaryRoomDepth) :=
  branchingLadderValue_uniformFixed binaryRoomGraph binaryRoomDepth
    binaryRoomDepth_isDepth hδ

/-- Coordinate formula for every uniform solution on the Boolean-word tree. -/
theorem eq_binaryBranchingLadderValue {q δ v : ℝ} (hδ : δ ≤ 1)
    {w : List Bool → ℝ} (hw : UniformRoomFixed binaryRoomGraph q δ v w) (l : List Bool) :
    w l = 1 + (δ / (2 - δ)) ^ (l.length + 1) * (v - 1) := by
  simpa [binaryRoomDepth] using
    (apply_eq_branchingLadderValue binaryRoomGraph binaryRoomDepth
      binaryRoomDepth_isDepth hδ hw l)

end SafeAgents.OpenHier.WellFoundedBranchingRooms

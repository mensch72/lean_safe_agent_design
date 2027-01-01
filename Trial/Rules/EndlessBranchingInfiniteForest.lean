import Trial.Rules.EndlessBranchingRankedRooms

/-!
# Infinite well-founded branching forests

The ranked-room existence theorem in `EndlessBranchingRankedRooms` is stated
without a finiteness assumption in its hypothesis `∀ i, rank i ≤ N`, but the
unconditional `exists_roomSolution` assumes `[Fintype ι]`.  Here we remove that
assumption: for an arbitrary type `ι` with a strictly rank-decreasing successor
map `next : ι → Option ι`, we construct a room solution by well-founded
recursion on `rank`.

The recursion is run with a constant codomain, the subtype
`{z // z ∈ Icc (min 1 v) (max 1 v)}`.  This keeps the well-founded recursion
non-dependent, so the equation lemma is the ordinary `WellFounded.fix_eq`, while
still carrying the interval invariant needed to choose the next fixed point.

We then package existence and uniqueness, check compatibility with the finite
layer solutions, and instantiate on the infinite full binary tree whose nodes are
`List Bool` (oriented towards the empty list).
-/

namespace SafeAgents.OpenHier.BranchingInfiniteForest

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.BranchingRankedRooms

variable {ι : Type*}

/-- A room value at the terminal edge `v` is positive and lies in the usual
terminal interval. -/
abbrev RoomValue (v : ℝ) :=
  { z : ℝ // z ∈ Icc (min 1 v) (max 1 v) }

/-- A fixed point of the room map with any outside value in the terminal
interval exists and can be chosen inside the terminal interval. -/
theorem exists_roomFixed_of_mem (_G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) {out : ℝ}
    (hout : out ∈ Icc (min 1 v) (max 1 v)) :
    ∃ z ∈ Icc (min 1 v) (max 1 v),
      IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) out) z := by
  obtain ⟨z, hz, hfix⟩ :=
    selfRoomMap_exists_fixedPoint (φ := φ) (e₀ := D.e₀ i) (e₁ := D.e₁ i)
      (e₂ := D.e₂ i) (v := out) hφc hφ (pos_of_mem_roomInterval hv hout)
      (D.e₀_pos i) (D.e₀_le_one i) (D.e₁_pos i) (D.e₁_le_one i)
      (D.e₂_pos i) (D.e₂_le_one i)
  exact ⟨z, roomInterval_subset hout hz, hfix⟩

/-- Choose, noncomputably, a fixed point in the terminal interval. -/
noncomputable def roomPick (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) (out : ℝ)
    (hout : out ∈ Icc (min 1 v) (max 1 v)) : RoomValue v :=
  ⟨Classical.choose (exists_roomFixed_of_mem G hφc hφ D hv i hout),
    (Classical.choose_spec (exists_roomFixed_of_mem G hφc hφ D hv i hout)).1⟩

/-- The chosen fixed point lies in the terminal interval. -/
theorem roomPick_mem (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) (out : ℝ)
    (hout : out ∈ Icc (min 1 v) (max 1 v)) :
    (roomPick G hφc hφ D hv i out hout).1 ∈ Icc (min 1 v) (max 1 v) :=
  (roomPick G hφc hφ D hv i out hout).2

/-- The chosen point satisfies the room-local fixed-point equation. -/
theorem roomPick_fixed (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) (out : ℝ)
    (hout : out ∈ Icc (min 1 v) (max 1 v)) :
    IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) out)
      (roomPick G hφc hφ D hv i out hout).1 :=
  (Classical.choose_spec (exists_roomFixed_of_mem G hφc hφ D hv i hout)).2

/-- **Well-founded construction of the room solution.**  The recursion has
constant codomain `RoomValue v`, hence its equation lemma is the ordinary
`WellFounded.fix_eq`; no dependent elimination is involved. -/
noncomputable def forestSolutionWf (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) : ι → RoomValue v :=
  WellFounded.fix (measure G.rank).wf
    (fun i rec =>
      match h : G.next i with
      | none => roomPick G hφc hφ D hv i v (edge_mem_roomInterval v)
      | some j =>
          roomPick G hφc hφ D hv i
            (rec j (G.rank_next_lt i j h)).1
            (rec j (G.rank_next_lt i j h)).2)

/-- The well-founded recursion equation for `forestSolutionWf`. -/
theorem forestSolutionWf_eq (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    forestSolutionWf G hφc hφ D hv i =
      match _h : G.next i with
      | none => roomPick G hφc hφ D hv i v (edge_mem_roomInterval v)
      | some j =>
          roomPick G hφc hφ D hv i
            (forestSolutionWf G hφc hφ D hv j).1
            (forestSolutionWf G hφc hφ D hv j).2 := by
  rw [forestSolutionWf, WellFounded.fix_eq]

/-- Terminal case of the well-founded recursion equation. -/
theorem forestSolutionWf_eq_none (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) {i : ι}
    (hnext : G.next i = none) :
    forestSolutionWf G hφc hφ D hv i =
      roomPick G hφc hφ D hv i v (edge_mem_roomInterval v) := by
  rw [forestSolutionWf_eq, hnext]

/-- Successor case of the well-founded recursion equation. -/
theorem forestSolutionWf_eq_some (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) {i j : ι}
    (hnext : G.next i = some j) :
    forestSolutionWf G hφc hφ D hv i =
      roomPick G hφc hφ D hv i
        (forestSolutionWf G hφc hφ D hv j).1
        (forestSolutionWf G hφc hφ D hv j).2 := by
  rw [forestSolutionWf_eq, hnext]

/-- The real-valued room solution on an arbitrary rank-decreasing branching
forest. -/
noncomputable def forestSolution (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) : ι → ℝ :=
  fun i => (forestSolutionWf G hφc hφ D hv i).1

/-- Every room value lies in the terminal interval. -/
theorem forestSolution_mem (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    forestSolution G hφc hφ D hv i ∈ Icc (min 1 v) (max 1 v) :=
  forestSolutionWf G hφc hφ D hv i |>.2

/-- Every room value is positive. -/
theorem forestSolution_pos (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    0 < forestSolution G hφc hφ D hv i :=
  pos_of_mem_roomInterval hv (forestSolution_mem G hφc hφ D hv i)

/-- Every room satisfies its room-local fixed-point equation. -/
theorem forestSolution_fixed (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (i : ι) :
    RoomFixed G φ D v (forestSolution G hφc hφ D hv) i := by
  unfold RoomFixed
  cases hnext : G.next i with
  | none =>
      have hval := forestSolutionWf_eq_none G hφc hφ D hv hnext
      have hfix := roomPick_fixed G hφc hφ D hv i v (edge_mem_roomInterval v)
      simpa [forestSolution, outside, hnext, hval] using hfix
  | some j =>
      have hval := forestSolutionWf_eq_some G hφc hφ D hv hnext
      have hfix := roomPick_fixed G hφc hφ D hv i
        (forestSolutionWf G hφc hφ D hv j).1
        (forestSolutionWf G hφc hφ D hv j).2
      simpa [forestSolution, outside, hnext, hval] using hfix

/-- **Existence on an arbitrary rank-decreasing branching forest.**  No
finiteness or bounded-rank assumption on `ι` is needed. -/
theorem exists_forestSolution (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed G φ D v w i :=
  ⟨forestSolution G hφc hφ D hv,
    forestSolution_pos G hφc hφ D hv,
    forestSolution_mem G hφc hφ D hv,
    forestSolution_fixed G hφc hφ D hv⟩

/-- Restricting the well-founded solution to rooms of rank below `n` gives a
`LayerSolution`.  Thus the well-founded construction extends every finite
layer. -/
theorem layerSolution_forestSolution (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    LayerSolution G φ D v n (forestSolution G hφc hφ D hv) := by
  intro i _
  exact ⟨forestSolution_pos G hφc hφ D hv i,
    forestSolution_mem G hφc hφ D hv i,
    forestSolution_fixed G hφc hφ D hv i⟩

/-- **Unique existence under room-local uniqueness on positive values.** -/
theorem exists_unique_forestSolution_of_uniqueOn (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v)
    (hunique : RoomUniqueOn φ D (Ioi 0)) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed G φ D v w i := by
  obtain ⟨w, hwpos, hwmem, hwfix⟩ := exists_forestSolution G hφc hφ D hv
  refine ⟨w, ⟨hwpos, hwmem, hwfix⟩, ?_⟩
  rintro w' ⟨hw'pos, _, hw'fix⟩
  exact (roomFixedPoints_unique_on G hunique hwpos hw'pos hwfix hw'fix).symm

/-- **Unique existence under a common room-wise contraction bound.**  Uniqueness
is the existing well-founded rank-induction theorem
`roomFixedPoints_unique_of_contractionOn`. -/
theorem exists_unique_forestSolution_of_contractionOn (G : RoomGraph ι)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : ι) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x)
        (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z y) ≤ K * dist x y) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed G φ D v w i := by
  obtain ⟨w, hwpos, hwmem, hwfix⟩ := exists_forestSolution G hφc hφ D hv
  refine ⟨w, ⟨hwpos, hwmem, hwfix⟩, ?_⟩
  rintro w' ⟨hw'pos, _, hw'fix⟩
  exact (roomFixedPoints_unique_of_contractionOn G hK0 hK1 hcontract
    hwpos hw'pos hwfix hw'fix).symm

/-- **Unique existence under strict monotonicity of `x - selfRoomMap … x`.** -/
theorem exists_unique_forestSolution_of_strictMono_sub (G : RoomGraph ι)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v)
    (hmono : ∀ (i : ι) (z : ℝ),
      StrictMonoOn (fun x => x - selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x) (Ioi 0)) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed G φ D v w i := by
  obtain ⟨w, hwpos, hwmem, hwfix⟩ := exists_forestSolution G hφc hφ D hv
  refine ⟨w, ⟨hwpos, hwmem, hwfix⟩, ?_⟩
  rintro w' ⟨hw'pos, _, hw'fix⟩
  exact (roomFixedPoints_unique_of_strictMono_sub G hmono hwpos hw'pos hwfix hw'fix).symm

/-- Uniqueness of a solution of the well-founded construction when a positive
solution exists. -/
theorem forestSolution_eq_of_uniqueOn (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v)
    (hunique : RoomUniqueOn φ D (Ioi 0)) {w : ι → ℝ}
    (hwpos : ∀ i, 0 < w i) (hwfix : ∀ i, RoomFixed G φ D v w i) :
    w = forestSolution G hφc hφ D hv :=
  roomFixedPoints_unique_on G hunique hwpos
    (forestSolution_pos G hφc hφ D hv)
    hwfix (forestSolution_fixed G hφc hφ D hv)

/-- Constant level-reading probability is continuous. -/
theorem continuous_constProbability (q : ℝ) : Continuous (constantProbability q) := by
  unfold constantProbability
  exact continuous_const

/-- Room discounts all equal to `δ`. -/
noncomputable def constantDiscounts (ι : Type*) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : RoomDiscounts ι where
  e₀ := fun _ => δ
  e₁ := fun _ => δ
  e₂ := fun _ => δ
  e₀_pos := fun _ => hδ0
  e₀_le_one := fun _ => hδ1
  e₁_pos := fun _ => hδ0
  e₁_le_one := fun _ => hδ1
  e₂_pos := fun _ => hδ0
  e₂_le_one := fun _ => hδ1

/-- With a constant reading probability and equal discounts, the well-founded
room solution is the explicit depth ladder. -/
theorem forestSolution_uniform_eq_branchingLadderValue (G : RoomGraph ι)
    (depth : ι → ℕ) (hdepth : RoomDepth G depth) {q δ v : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hv : 0 < v) :
    forestSolution G (continuous_constProbability q) (fun _ => hq)
        (constantDiscounts ι δ hδ0 hδ1) hv =
      branchingLadderValue δ v depth := by
  apply eq_branchingLadderValue_of_uniformFixed (q := q) G depth hdepth hδ1
  intro i
  have hfix := forestSolution_fixed G (continuous_constProbability q) (fun _ => hq)
    (constantDiscounts ι δ hδ0 hδ1) hv i
  simpa [RoomFixed, UniformRoomFixed, constantDiscounts, IsFixedPt] using hfix

/-! ## The infinite full binary tree on `List Bool`

`List Bool` is the infinite full binary tree: the empty list is the root, and
`b :: xs` has parent `xs`.  The successor map towards the root is `List.tail`
(or `none` at the root), and `List.length` strictly decreases. -/

namespace FullBinary

/-- Parent map of the infinite full binary tree. -/
def next : List Bool → Option (List Bool)
  | [] => none
  | _ :: xs => some xs

/-- Rank is the length of the list. -/
def rank : List Bool → ℕ := List.length

/-- The parent has strictly smaller length. -/
theorem rank_next_lt : ∀ i j : List Bool, next i = some j → rank j < rank i := by
  intro i j h
  cases i with
  | nil => simp [next] at h
  | cons b xs =>
      simp only [next, Option.some.injEq] at h
      subst j
      simp [rank]

/-- The infinite full binary tree as a ranked branching room graph. -/
def roomGraph : RoomGraph (List Bool) where
  next := next
  rank := rank
  rank_next_lt := rank_next_lt

/-- Exact depth to the root: the root itself has depth one. -/
def depth (xs : List Bool) : ℕ := xs.length + 1

/-- `depth` is a `RoomDepth` witness on the infinite full binary tree. -/
theorem depth_isRoomDepth : RoomDepth roomGraph depth := by
  constructor
  · intro i hi
    cases i with
    | nil => simp [depth]
    | cons b xs => simp [roomGraph, next] at hi
  · intro i j hij
    cases i with
    | nil => simp [roomGraph, next] at hij
    | cons b xs =>
        simp only [roomGraph, next, Option.some.injEq] at hij
        subst j
        simp [depth]

/-- Existence of a positive room solution on the infinite full binary tree, for
any continuous `φ` valued in `[0,1]` and any room discounts. -/
theorem exists_solution {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RoomDiscounts (List Bool))
    {v : ℝ} (hv : 0 < v) :
    ∃ w : List Bool → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed roomGraph φ D v w i :=
  exists_forestSolution roomGraph hφc hφ D hv

/-- Under a contraction or strict-monotonicity hypothesis, the infinite full
binary tree has a unique positive room solution. -/
theorem exists_unique_solution_of_contractionOn {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts (List Bool)) {v : ℝ} (hv : 0 < v) {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : List Bool) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x)
        (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z y) ≤ K * dist x y) :
    ∃! w : List Bool → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed roomGraph φ D v w i :=
  exists_unique_forestSolution_of_contractionOn roomGraph hφc hφ D hv hK0 hK1 hcontract

/-- On the infinite full binary tree, the uniform room solution is explicitly
`1 + (δ/(2-δ))^(length xs + 1) (v - 1)`. -/
theorem uniform_value_formula {q δ v : ℝ} (hδ : δ ≤ 1)
    {w : List Bool → ℝ} (hw : UniformRoomFixed roomGraph q δ v w) (xs : List Bool) :
    w xs = 1 + (δ / (2 - δ)) ^ (xs.length + 1) * (v - 1) := by
  rw [eq_branchingLadderValue_of_uniformFixed roomGraph depth depth_isRoomDepth hδ hw]
  rfl

/-- The well-founded solution with constant reading weight `q` and equal
discounts `δ` is the explicit ladder value on the infinite full binary tree. -/
theorem forestSolution_uniform_value {q δ v : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hv : 0 < v) (xs : List Bool) :
    forestSolution roomGraph (continuous_constProbability q) (fun _ => hq)
        (constantDiscounts (List Bool) δ hδ0 hδ1) hv xs =
      1 + (δ / (2 - δ)) ^ (xs.length + 1) * (v - 1) := by
  rw [forestSolution_uniform_eq_branchingLadderValue roomGraph depth depth_isRoomDepth
    hq hδ0 hδ1 hv]
  simp [branchingLadderValue, depth, ladderSlope]

end FullBinary

/-! ## A second infinite example: the infinite one-way ray -/

namespace InfiniteRay

/-- The predecessor map on `ℕ`: `n + 1 ↦ n`, and `0` is terminal. -/
def next : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

/-- Rank on the ray is the natural number itself. -/
def rank : ℕ → ℕ := id

theorem rank_next_lt : ∀ i j : ℕ, next i = some j → rank j < rank i := by
  intro i j h
  cases i with
  | zero => simp [next] at h
  | succ n =>
      simp only [next, Option.some.injEq] at h
      subst j
      simp [rank]

/-- The infinite one-way ray as a ranked branching room graph. -/
def roomGraph : RoomGraph ℕ where
  next := next
  rank := rank
  rank_next_lt := rank_next_lt

/-- Exact depth to the terminal edge along the infinite ray. -/
def depth (n : ℕ) : ℕ := n + 1

theorem depth_isRoomDepth : RoomDepth roomGraph depth := by
  constructor
  · intro i hi
    cases i with
    | zero => simp [depth]
    | succ n => simp [roomGraph, next] at hi
  · intro i j hij
    cases i with
    | zero => simp [roomGraph, next] at hij
    | succ n =>
        simp only [roomGraph, next, Option.some.injEq] at hij
        subst j
        simp [depth]

/-- Existence of a room solution on the infinite one-way ray. -/
theorem exists_solution {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (D : RoomDiscounts ℕ)
    {v : ℝ} (hv : 0 < v) :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧
      ∀ i, RoomFixed roomGraph φ D v w i :=
  exists_forestSolution roomGraph hφc hφ D hv

end InfiniteRay

end SafeAgents.OpenHier.BranchingInfiniteForest

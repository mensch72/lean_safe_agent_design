import Trial.Rules.EndlessChainGeneralLadder
import Mathlib

/-!
# Branching level-reading rooms: dynamics and comparative statics

...
-/

namespace SafeAgents.OpenHier.BranchingDynamics

open Function
open Set
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.GeneralChainLadder

universe u

/-- A finite acyclic branching room graph.  `next i` is the successor of room
`i` (the room one step closer to the outside edge), and `rank` strictly
decreases along `next`.  Several rooms may share a successor, so the graph
branches away from the edge; a room with no successor reads the edge value. -/
structure BranchRoomGraph (ι : Type u) where
  next : ι → Option ι
  rank : ι → ℕ
  rank_lt : ∀ {i j : ι}, next i = some j → rank j < rank i

namespace BranchRoomGraph

variable {ι : Type u} (G : BranchRoomGraph ι)

/-- The outside value seen by room `i`: its successor's value, or the edge value. -/
def outside (v : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  match G.next i with
  | some j => w j
  | none => v

@[simp] theorem outside_of_next_eq_some {v : ℝ} {w : ι → ℝ} {i j : ι}
    (h : G.next i = some j) : G.outside v w i = w j := by
  simp [outside, h]

@[simp] theorem outside_of_next_eq_none {v : ℝ} {w : ι → ℝ} {i : ι}
    (h : G.next i = none) : G.outside v w i = v := by
  simp [outside, h]

end BranchRoomGraph

/-- The one-step level-reading map on a branching room graph. -/
noncomputable def branchRoomMap {ι : Type u} (G : BranchRoomGraph ι)
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (v : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i => selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (G.outside v w i) (w i)

/-- A fixed point of the branching room-local `selfRoomMap` system. -/
def BranchRoomFixed {ι : Type u} (G : BranchRoomGraph ι)
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (v : ℝ) (w : ι → ℝ) : Prop :=
  IsFixedPt (branchRoomMap G φ e₀ e₁ e₂ v) w

theorem branchRoomFixed_iff {ι : Type u} (G : BranchRoomGraph ι)
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (v : ℝ) (w : ι → ℝ) :
    BranchRoomFixed G φ e₀ e₁ e₂ v w ↔
      ∀ i, selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (G.outside v w i) (w i) = w i := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- The product of local affine slopes along the path from room `i` to the edge. -/
noncomputable def pathSlope {ι : Type u} (G : BranchRoomGraph ι) (a : ι → ℝ) (i : ι) : ℝ :=
  match h : G.next i with
  | none => a i
  | some j => a i * pathSlope G a j
termination_by G.rank i
decreasing_by exact G.rank_lt h

@[simp] theorem pathSlope_of_next_none {ι : Type u} (G : BranchRoomGraph ι)
    (a : ι → ℝ) {i : ι} (h : G.next i = none) : pathSlope G a i = a i := by
  rw [pathSlope.eq_1, h]

@[simp] theorem pathSlope_of_next_some {ι : Type u} (G : BranchRoomGraph ι)
    (a : ι → ℝ) {i j : ι} (h : G.next i = some j) :
    pathSlope G a i = a i * pathSlope G a j := by
  rw [pathSlope.eq_1, h]

/-- The explicit affine room value: intercept one, slope `pathSlope`, and edge value `v`. -/
noncomputable def branchValue {ι : Type u} (G : BranchRoomGraph ι) (a : ι → ℝ) (v : ℝ)
    (i : ι) : ℝ :=
  1 + pathSlope G a i * (v - 1)


/-- An affine room system: every room's self-map is affine in its outside value
with local slope `a i`, independently of the room's own value argument. -/
def RoomMapAffine {ι : Type u} (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (a : ι → ℝ) : Prop :=
  ∀ (i : ι) (outside w : ℝ),
    selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) outside w = 1 + a i * (outside - 1)

/-- Equal staying discounts make the level-reading weight cancel, so the room
map is affine with slope `e₀ i / (2 - e₁ i)`. -/
theorem roomMapAffine_of_staying_eq {ι : Type u} (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ)
    (h12 : ∀ i, e₁ i = e₂ i) :
    RoomMapAffine φ e₀ e₁ e₂ (fun i => e₀ i / (2 - e₁ i)) := by
  intro i outside w
  dsimp only
  have hlev : levelDiscount φ (e₁ i) (e₂ i) w = e₁ i := by
    unfold levelDiscount mixedDiscount
    rw [h12 i]
    ring
  unfold selfRoomMap
  rw [hlev]
  unfold roomValueMap
  rw [h12 i]
  ring

/-- A constant reading weight also makes every room map affine, with slope
`e₀ i / (2 - mixedDiscount q (e₁ i) (e₂ i))`. -/
theorem roomMapAffine_of_constantWeight {ι : Type u} (q : ℝ)
    (e₀ e₁ e₂ : ι → ℝ) :
    RoomMapAffine (fun _ => q) e₀ e₁ e₂
      (fun i => e₀ i / (2 - mixedDiscount q (e₁ i) (e₂ i))) := by
  intro i outside w
  dsimp only
  unfold selfRoomMap levelDiscount roomValueMap
  ring

section Affine

variable {ι : Type u} (G : BranchRoomGraph ι) {φ : ℝ → ℝ}
  {e₀ e₁ e₂ a : ι → ℝ} {v : ℝ}

/-- Under an affine room system, the explicit path-product value is a branching
room solution. -/
theorem branchValue_isFixed_of_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) :
    BranchRoomFixed G φ e₀ e₁ e₂ v (branchValue G a v) := by
  rw [branchRoomFixed_iff]
  intro i
  rw [hAff i (G.outside v (branchValue G a v) i) (branchValue G a v i)]
  cases hnext : G.next i with
  | none =>
      have hpi : pathSlope G a i = a i := pathSlope_of_next_none G a hnext
      rw [G.outside_of_next_eq_none hnext]
      unfold branchValue
      rw [hpi]
  | some j =>
      have hpi : pathSlope G a i = a i * pathSlope G a j :=
        pathSlope_of_next_some G a hnext
      rw [G.outside_of_next_eq_some hnext]
      unfold branchValue
      rw [hpi]
      ring

/-- Under an affine room system, every branching room solution is the explicit
path-product value.  The proof is well-founded induction on the graph rank. -/
theorem eq_branchValue_of_fixed_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a)
    {w : ι → ℝ} (hw : BranchRoomFixed G φ e₀ e₁ e₂ v w) :
    w = branchValue G a v := by
  have key : ∀ n (i : ι), G.rank i = n → w i = branchValue G a v i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        have hfix : 1 + a i * (G.outside v w i - 1) = w i := by
          have h := congrFun hw i
          unfold branchRoomMap at h
          rw [hAff i (G.outside v w i) (w i)] at h
          exact h
        cases hnext : G.next i with
        | none =>
            rw [G.outside_of_next_eq_none hnext] at hfix
            rw [← hfix]
            unfold branchValue
            rw [pathSlope_of_next_none G a hnext]
        | some j =>
            have hlt : G.rank j < n := by
              rw [← hi]
              exact G.rank_lt hnext
            have hwj : w j = branchValue G a v j := ih (G.rank j) hlt j rfl
            rw [G.outside_of_next_eq_some hnext, hwj] at hfix
            rw [← hfix]
            unfold branchValue
            rw [pathSlope_of_next_some G a hnext]
            ring
  funext i
  exact key (G.rank i) i rfl

/-- The affine branching fixed point is unique. -/
theorem branchValue_unique_of_affine
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a)
    {w w' : ι → ℝ}
    (hw : BranchRoomFixed G φ e₀ e₁ e₂ v w)
    (hw' : BranchRoomFixed G φ e₀ e₁ e₂ v w') :
    w = w' :=
  (eq_branchValue_of_fixed_affine G hAff hw).trans
    (eq_branchValue_of_fixed_affine G hAff hw').symm

end Affine

section PathSlopeBounds

variable {ι : Type u} (G : BranchRoomGraph ι) (a : ι → ℝ)

/-- A path product of nonnegative slopes is nonnegative. -/
theorem pathSlope_nonneg (ha0 : ∀ i, 0 ≤ a i) : ∀ i, 0 ≤ pathSlope G a i := by
  have key : ∀ n (i : ι), G.rank i = n → 0 ≤ pathSlope G a i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        cases hnext : G.next i with
        | none =>
            rw [pathSlope_of_next_none G a hnext]
            exact ha0 i
        | some j =>
            have hlt : G.rank j < n := by
              rw [← hi]
              exact G.rank_lt hnext
            rw [pathSlope_of_next_some G a hnext]
            exact mul_nonneg (ha0 i) (ih (G.rank j) hlt j rfl)
  intro i
  exact key (G.rank i) i rfl

/-- A path product of slopes at most one is at most one. -/
theorem pathSlope_le_one (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∀ i, pathSlope G a i ≤ 1 := by
  have key : ∀ n (i : ι), G.rank i = n → pathSlope G a i ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        cases hnext : G.next i with
        | none =>
            rw [pathSlope_of_next_none G a hnext]
            exact ha1 i
        | some j =>
            have hlt : G.rank j < n := by
              rw [← hi]
              exact G.rank_lt hnext
            have hlej : pathSlope G a j ≤ 1 := ih (G.rank j) hlt j rfl
            have hnonj : 0 ≤ pathSlope G a j := pathSlope_nonneg G a ha0 j
            rw [pathSlope_of_next_some G a hnext]
            calc
              a i * pathSlope G a j ≤ 1 * 1 :=
                mul_le_mul (ha1 i) hlej hnonj zero_le_one
              _ = 1 := one_mul 1
  intro i
  exact key (G.rank i) i rfl

/-- Away from the edge, a path product of positive slopes is positive. -/
theorem pathSlope_pos (ha0 : ∀ i, 0 < a i) : ∀ i, 0 < pathSlope G a i := by
  have key : ∀ n (i : ι), G.rank i = n → 0 < pathSlope G a i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        cases hnext : G.next i with
        | none =>
            rw [pathSlope_of_next_none G a hnext]
            exact ha0 i
        | some j =>
            have hlt : G.rank j < n := by
              rw [← hi]
              exact G.rank_lt hnext
            rw [pathSlope_of_next_some G a hnext]
            exact mul_pos (ha0 i) (ih (G.rank j) hlt j rfl)
  intro i
  exact key (G.rank i) i rfl

/-- Local interval bounds `0 ≤ a i ≤ 1` put every room value between `1` and
the edge value `v`. -/
theorem branchValue_mem_Icc {v : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (i : ι) :
    branchValue G a v i ∈ Icc (min 1 v) (max 1 v) := by
  have hs := pathSlope_nonneg G a ha0 i
  have hsl := pathSlope_le_one G a ha0 ha1 i
  unfold branchValue
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, max_eq_right hv1]
    constructor <;> nlinarith
  · rw [min_eq_right hv1, max_eq_left hv1]
    constructor <;> nlinarith

/-- The explicit value at a positive edge value is positive. -/
theorem branchValue_pos {v : ℝ} (hv : 0 < v)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (i : ι) :
    0 < branchValue G a v i := by
  have hmem := branchValue_mem_Icc (G := G) (a := a) (v := v) ha0 ha1 i
  exact (lt_min zero_lt_one hv).trans_le hmem.1

/-- Exact difference formula for two edge values. -/
theorem branchValue_sub_branchValue (v v' : ℝ) (i : ι) :
    branchValue G a v i - branchValue G a v' i = pathSlope G a i * (v - v') := by
  unfold branchValue
  ring

/-- Room values are strictly increasing in the edge value when the path slope is positive. -/
theorem branchValue_strictMono_edge (i : ι) {v v' : ℝ}
    (hpos : 0 < pathSlope G a i) (hvv' : v < v') :
    branchValue G a v i < branchValue G a v' i := by
  unfold branchValue
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hvv' 1) hpos
  linarith

/-- Room values are monotone in the edge value under nonnegative slopes. -/
theorem branchValue_mono_edge (ha0 : ∀ i, 0 ≤ a i) {v v' : ℝ} (hvv' : v ≤ v')
    (i : ι) : branchValue G a v i ≤ branchValue G a v' i := by
  unfold branchValue
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hvv' 1) (pathSlope_nonneg G a ha0 i)
  linarith

/-- Changing the edge value changes every room value by exactly the absolute
path slope times the edge change. -/
theorem abs_branchValue_sub_eq (v v' : ℝ) (i : ι) :
    |branchValue G a v i - branchValue G a v' i| =
      |pathSlope G a i| * |v - v'| := by
  rw [branchValue_sub_branchValue, abs_mul]

/-- With slopes in `[0,1]`, room values are 1-Lipschitz in the edge value. -/
theorem abs_branchValue_sub_le (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (v v' : ℝ) (i : ι) :
    |branchValue G a v i - branchValue G a v' i| ≤ |v - v'| := by
  rw [abs_branchValue_sub_eq, abs_of_nonneg (pathSlope_nonneg G a ha0 i)]
  exact mul_le_of_le_one_left (abs_nonneg (v - v'))
    (pathSlope_le_one G a ha0 ha1 i)

end PathSlopeBounds

section ComparativeStatics

variable {ι : Type u} (G : BranchRoomGraph ι) {a b : ι → ℝ}

/-- Path products are monotone in the local slopes. -/
theorem pathSlope_mono (ha0 : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    ∀ i, pathSlope G a i ≤ pathSlope G b i := by
  have hb0 : ∀ i, 0 ≤ b i := fun i => (ha0 i).trans (hab i)
  have key : ∀ n (i : ι), G.rank i = n → pathSlope G a i ≤ pathSlope G b i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi
        cases hnext : G.next i with
        | none =>
            rw [pathSlope_of_next_none G a hnext, pathSlope_of_next_none G b hnext]
            exact hab i
        | some j =>
            have hlt : G.rank j < n := by
              rw [← hi]
              exact G.rank_lt hnext
            have hlej : pathSlope G a j ≤ pathSlope G b j :=
              ih (G.rank j) hlt j rfl
            rw [pathSlope_of_next_some G a hnext, pathSlope_of_next_some G b hnext]
            exact mul_le_mul (hab i) hlej (pathSlope_nonneg G a ha0 j) (hb0 i)
  intro i
  exact key (G.rank i) i rfl

/-- At or above edge value one, increasing local slopes increases every room value. -/
theorem branchValue_mono_slopes_of_one_le {v : ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hv : 1 ≤ v) (i : ι) :
    branchValue G a v i ≤ branchValue G b v i := by
  unfold branchValue
  have h := mul_le_mul_of_nonneg_right (pathSlope_mono G ha0 hab i) (sub_nonneg.mpr hv)
  linarith

/-- At or below edge value one, increasing local slopes decreases every room value. -/
theorem branchValue_mono_slopes_of_le_one {v : ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hv : v ≤ 1) (i : ι) :
    branchValue G b v i ≤ branchValue G a v i := by
  have h1 : 0 ≤ 1 - v := sub_nonneg.mpr hv
  have hmul := mul_le_mul_of_nonneg_left (pathSlope_mono G ha0 hab i) h1
  calc
    branchValue G b v i = 1 - (1 - v) * pathSlope G b i := by
      unfold branchValue
      ring
    _ ≤ 1 - (1 - v) * pathSlope G a i := by linarith
    _ = branchValue G a v i := by
      unfold branchValue
      ring

end ComparativeStatics

section Iteration

variable {ι : Type u} (G : BranchRoomGraph ι) {φ : ℝ → ℝ}
  {e₀ e₁ e₂ a : ι → ℝ} {v : ℝ}

/-- For an affine room system, one step of the branching level-reading map
replaces a room by the affine function of its successor's current value. -/
theorem iterate_branchRoomMap_eq_branchValue_of_rank_lt
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (w : ι → ℝ) :
    ∀ (k : ℕ) (i : ι), G.rank i < k →
      (branchRoomMap G φ e₀ e₁ e₂ v)^[k] w i = branchValue G a v i := by
  have key : ∀ n (i : ι), G.rank i = n → ∀ k : ℕ, n < k →
      (branchRoomMap G φ e₀ e₁ e₂ v)^[k] w i = branchValue G a v i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i hi k hk
        cases k with
        | zero => omega
        | succ k' =>
            have hstep : (branchRoomMap G φ e₀ e₁ e₂ v)^[k'.succ] w i =
                selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
                  (G.outside v ((branchRoomMap G φ e₀ e₁ e₂ v)^[k'] w) i)
                  (((branchRoomMap G φ e₀ e₁ e₂ v)^[k'] w) i) := by
              rw [Function.iterate_succ_apply']
              rfl
            rw [hstep, hAff i]
            cases hnext : G.next i with
            | none =>
                rw [G.outside_of_next_eq_none hnext]
                unfold branchValue
                rw [pathSlope_of_next_none G a hnext]
            | some j =>
                have hlt : G.rank j < n := by
                  rw [← hi]
                  exact G.rank_lt hnext
                have hjlt : G.rank j < k' := by omega
                have hwj : (branchRoomMap G φ e₀ e₁ e₂ v)^[k'] w j =
                    branchValue G a v j :=
                  ih (G.rank j) hlt j rfl k' hjlt
                rw [G.outside_of_next_eq_some hnext, hwj]
                unfold branchValue
                rw [pathSlope_of_next_some G a hnext]
                ring
  intro k i hk
  exact key (G.rank i) i rfl k hk

/-- If `k` exceeds every room rank, then `k` iterations of the branching
level-reading map send every initial vector to the unique affine solution. -/
theorem iterate_branchRoomMap_eq_branchValue_of_forall_rank_lt
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) (w : ι → ℝ) {k : ℕ}
    (hk : ∀ i, G.rank i < k) :
    (branchRoomMap G φ e₀ e₁ e₂ v)^[k] w = branchValue G a v := by
  funext i
  exact iterate_branchRoomMap_eq_branchValue_of_rank_lt G hAff w k i (hk i)

/-- On a finite branching graph there is a uniform finite time `K` after which
the level-reading iteration has reached the unique affine solution, from every
initial value vector. -/
theorem exists_uniform_iterate_eq_branchValue [Fintype ι]
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) :
    ∃ K : ℕ, ∀ w : ι → ℝ,
      (branchRoomMap G φ e₀ e₁ e₂ v)^[K] w = branchValue G a v := by
  classical
  let K : ℕ := (Finset.univ.sup fun i : ι => G.rank i) + 1
  refine ⟨K, fun w => ?_⟩
  apply iterate_branchRoomMap_eq_branchValue_of_forall_rank_lt G hAff w
  intro i
  dsimp [K]
  have hle : G.rank i ≤ Finset.univ.sup (fun j : ι => G.rank j) :=
    Finset.le_sup (Finset.mem_univ i)
  omega

end Iteration

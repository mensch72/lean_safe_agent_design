import Trial.Rules.EndlessChainGeneralLadder
import Trial.Rules.EndlessChainNonunique

/-!
# Level-reading rooms on a finite rank-decreasing branching graph

Each room has at most one leaving successor.  Thus several rooms may leave to the
same successor (a branching forest oriented towards its terminal edges), while
strict decrease of `rank` rules out cycles.  The scalar room equations are solved
one rank at a time; no well-founded recursive definition is needed.
-/

namespace SafeAgents.OpenHier.BranchingRankedRooms

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.ChainComparativeStatics
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.ChainNonunique

/-- A finite-room graph oriented towards terminal edges.  `next i = none` means
that the leaving action at `i` goes directly to the edge. -/
structure RoomGraph (ι : Type*) where
  next : ι → Option ι
  rank : ι → ℕ
  rank_next_lt : ∀ i j, next i = some j → rank j < rank i

/-- Discounts at the rooms, with the bounds needed by the one-room fixed-point theorem. -/
structure RoomDiscounts (ι : Type*) where
  e₀ : ι → ℝ
  e₁ : ι → ℝ
  e₂ : ι → ℝ
  e₀_pos : ∀ i, 0 < e₀ i
  e₀_le_one : ∀ i, e₀ i ≤ 1
  e₁_pos : ∀ i, 0 < e₁ i
  e₁_le_one : ∀ i, e₁ i ≤ 1
  e₂_pos : ∀ i, 0 < e₂ i
  e₂_le_one : ∀ i, e₂ i ≤ 1

/-- The value outside room `i`: its successor's value, or the terminal edge value. -/
def outside {ι : Type*} (G : RoomGraph ι) (v : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  match G.next i with
  | some j => w j
  | none => v

/-- The room-local self-referential fixed-point equation. -/
def RoomFixed {ι : Type*} (G : RoomGraph ι) (φ : ℝ → ℝ) (D : RoomDiscounts ι)
    (v : ℝ) (w : ι → ℝ) (i : ι) : Prop :=
  IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) (outside G v w i)) (w i)

/-- Values on all rooms of rank below `n` are positive, lie between `1` and the
terminal edge value, and satisfy their room equations. -/
def LayerSolution {ι : Type*} (G : RoomGraph ι) (φ : ℝ → ℝ) (D : RoomDiscounts ι)
    (v : ℝ) (n : ℕ) (w : ι → ℝ) : Prop :=
  ∀ i, G.rank i < n →
    0 < w i ∧ w i ∈ Icc (min 1 v) (max 1 v) ∧ RoomFixed G φ D v w i

/-- The closed interval between `1` and `v` contains `v`. -/
theorem edge_mem_roomInterval (v : ℝ) : v ∈ Icc (min 1 v) (max 1 v) :=
  ⟨min_le_right _ _, le_max_right _ _⟩

/-- Every element of the interval between `1` and a positive `v` is positive. -/
theorem pos_of_mem_roomInterval {v z : ℝ} (hv : 0 < v)
    (hz : z ∈ Icc (min 1 v) (max 1 v)) : 0 < z :=
  (lt_min zero_lt_one hv).trans_le hz.1

/-- If `z` lies between `1` and `v`, the interval between `1` and `z` is contained
in the interval between `1` and `v`. -/
theorem roomInterval_subset {v z : ℝ} (hz : z ∈ Icc (min 1 v) (max 1 v)) :
    Icc (min 1 z) (max 1 z) ⊆ Icc (min 1 v) (max 1 v) := by
  intro x hx
  constructor
  · exact (le_min (min_le_left _ _) hz.1).trans hx.1
  · exact hx.2.trans (max_le (le_max_left _ _) hz.2)

/-- Outside a room of rank `n`, an already constructed layer-`n` solution is
positive and lies in the terminal room interval. -/
theorem outside_mem_of_rank_eq {ι : Type*} {G : RoomGraph ι} {φ : ℝ → ℝ}
    {D : RoomDiscounts ι} {v : ℝ} {n : ℕ} {w : ι → ℝ}
    (hw : LayerSolution G φ D v n w) (i : ι) (hi : G.rank i = n) :
    outside G v w i ∈ Icc (min 1 v) (max 1 v) := by
  cases hnext : G.next i with
  | none => simp [outside, hnext]
  | some j =>
      have hj : G.rank j < n := by
        have h := G.rank_next_lt i j hnext
        omega
      simpa [outside, hnext] using (hw j hj).2.1

/-- **Rank-by-rank existence.**  After `n` steps, all rooms of rank below `n` have
been solved.  At the successor step, all new rooms have rank exactly `n`, so their
successors belong to the old layer and the new rooms can be solved simultaneously. -/
theorem exists_layerSolution {ι : Type*} (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∃ w : ι → ℝ, LayerSolution G φ D v n w := by
  induction n with
  | zero =>
      refine ⟨fun _ => v, ?_⟩
      intro i hi
      omega
  | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      have hnew (i : ι) (hi : G.rank i = n) :
          ∃ z ∈ Icc (min 1 v) (max 1 v),
            IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) (outside G v w i)) z := by
        have hout : outside G v w i ∈ Icc (min 1 v) (max 1 v) :=
          outside_mem_of_rank_eq hw i hi
        obtain ⟨z, hz, hfix⟩ :=
          selfRoomMap_exists_fixedPoint (φ := φ) (e₀ := D.e₀ i) (e₁ := D.e₁ i)
            (e₂ := D.e₂ i) (v := outside G v w i) hφc hφ
            (pos_of_mem_roomInterval hv hout) (D.e₀_pos i) (D.e₀_le_one i)
            (D.e₁_pos i) (D.e₁_le_one i) (D.e₂_pos i) (D.e₂_le_one i)
        exact ⟨z, roomInterval_subset hout hz, hfix⟩
      choose f hfmem hffix using hnew
      let w' : ι → ℝ := fun i => if hi : G.rank i = n then f i hi else w i
      have w'_of_eq {i : ι} (hi : G.rank i = n) : w' i = f i hi := by
        simp [w', hi]
      have w'_of_lt {i : ι} (hi : G.rank i < n) : w' i = w i := by
        have hne : ¬G.rank i = n := by omega
        simp [w', hne]
      have outside_w' {i : ι} (hi : G.rank i < n + 1) :
          outside G v w' i = outside G v w i := by
        cases hnext : G.next i with
        | none => simp [outside, hnext]
        | some j =>
            have hj : G.rank j < n := by
              have h := G.rank_next_lt i j hnext
              omega
            simp [outside, hnext, w'_of_lt hj]
      refine ⟨w', ?_⟩
      intro i hi
      by_cases hilow : G.rank i < n
      · have h := hw i hilow
        refine ⟨?_, ?_, ?_⟩
        · rw [w'_of_lt hilow]
          exact h.1
        · rw [w'_of_lt hilow]
          exact h.2.1
        · simpa only [RoomFixed, w'_of_lt hilow, outside_w' hi] using h.2.2
      · have hirank : G.rank i = n := by omega
        have hmem : f i hirank ∈ Icc (min 1 v) (max 1 v) := hfmem i hirank
        refine ⟨?_, ?_, ?_⟩
        · rw [w'_of_eq hirank]
          exact pos_of_mem_roomInterval hv hmem
        · rw [w'_of_eq hirank]
          exact hmem
        · simpa only [RoomFixed, w'_of_eq hirank, outside_w' hi] using hffix i hirank

/-- A bounded-rank graph has a positive room solution in the terminal interval. -/
theorem exists_roomSolution_of_rank_le {ι : Type*} (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) {N : ℕ}
    (hN : ∀ i, G.rank i ≤ N) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧ ∀ i, RoomFixed G φ D v w i := by
  obtain ⟨w, hw⟩ := exists_layerSolution G hφc hφ D hv (N + 1)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    exact (hw i (by have := hN i; omega)).1
  · intro i
    exact (hw i (by have := hN i; omega)).2.1
  · intro i
    exact (hw i (by have := hN i; omega)).2.2

/-- Every finite ranked branching graph has a positive room solution. -/
theorem exists_roomSolution {ι : Type*} [Fintype ι] (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, w i ∈ Icc (min 1 v) (max 1 v)) ∧ ∀ i, RoomFixed G φ D v w i := by
  let N : ℕ := Finset.univ.sup G.rank
  apply exists_roomSolution_of_rank_le G hφc hφ D hv (N := N)
  intro i
  simpa [N] using (Finset.le_sup (f := G.rank) (Finset.mem_univ i))

/-- Room-local uniqueness on a common set, uniformly in the outside value. -/
def RoomUniqueOn {ι : Type*} (φ : ℝ → ℝ) (D : RoomDiscounts ι) (s : Set ℝ) : Prop :=
  ∀ (i : ι) (z x y : ℝ), x ∈ s → y ∈ s →
    IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z) x →
    IsFixedPt (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z) y → x = y

/-- **Rank-induction uniqueness.**  Once all successor values agree, the two
outside values agree and the assumed one-room uniqueness applies. -/
theorem roomFixedPoints_unique_on {ι : Type*} (G : RoomGraph ι) {φ : ℝ → ℝ}
    {D : RoomDiscounts ι} {v : ℝ} {s : Set ℝ} {w w' : ι → ℝ}
    (hunique : RoomUniqueOn φ D s) (hw : ∀ i, w i ∈ s) (hw' : ∀ i, w' i ∈ s)
    (hfixed : ∀ i, RoomFixed G φ D v w i) (hfixed' : ∀ i, RoomFixed G φ D v w' i) :
    w = w' := by
  have key : ∀ n : ℕ, ∀ j : ι, G.rank j = n → w j = w' j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        have hout : outside G v w j = outside G v w' j := by
          cases hnext : G.next j with
          | none => simp [outside, hnext]
          | some k =>
              have hlt : G.rank k < n := by
                have h := G.rank_next_lt j k hnext
                omega
              simp only [outside, hnext]
              exact ih (G.rank k) hlt k rfl
        apply hunique j (outside G v w j) (w j) (w' j) (hw j) (hw' j)
        · exact hfixed j
        · rw [hout]
          exact hfixed' j
  funext i
  exact key (G.rank i) i rfl

/-- A common room-wise contraction bound gives room-local uniqueness. -/
theorem roomUniqueOn_of_contractionOn {ι : Type*} {φ : ℝ → ℝ} {D : RoomDiscounts ι}
    {s : Set ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : ι) (z : ℝ), ∀ x ∈ s, ∀ y ∈ s,
      dist (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x)
        (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z y) ≤ K * dist x y) :
    RoomUniqueOn φ D s := by
  intro i z x y hx hy hfix hfix'
  exact fixedPoint_unique_of_contractionOn
    (f := selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z) (s := s)
    hK0 hK1 (hcontract i z) hx hy hfix hfix'

/-- Strict monotonicity of `x - selfRoomMap … x` gives room-local uniqueness. -/
theorem roomUniqueOn_of_strictMono_sub {ι : Type*} {φ : ℝ → ℝ} {D : RoomDiscounts ι}
    {s : Set ℝ}
    (hmono : ∀ (i : ι) (z : ℝ),
      StrictMonoOn (fun x => x - selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x) s) :
    RoomUniqueOn φ D s := by
  intro i z x y hx hy hfix hfix'
  exact fixedPoint_unique_of_strictMono_sub (hmono i z) hx hy hfix hfix'

/-- Contraction at every room gives uniqueness of the whole positive room solution. -/
theorem roomFixedPoints_unique_of_contractionOn {ι : Type*} (G : RoomGraph ι)
    {φ : ℝ → ℝ} {D : RoomDiscounts ι} {v : ℝ} {w w' : ι → ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : ι) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x)
        (selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z y) ≤ K * dist x y)
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hfixed : ∀ i, RoomFixed G φ D v w i) (hfixed' : ∀ i, RoomFixed G φ D v w' i) :
    w = w' :=
  roomFixedPoints_unique_on G (roomUniqueOn_of_contractionOn hK0 hK1 hcontract)
    hw hw' hfixed hfixed'

/-- Strict monotonicity at every room gives uniqueness of the positive solution. -/
theorem roomFixedPoints_unique_of_strictMono_sub {ι : Type*} (G : RoomGraph ι)
    {φ : ℝ → ℝ} {D : RoomDiscounts ι} {v : ℝ} {w w' : ι → ℝ}
    (hmono : ∀ (i : ι) (z : ℝ),
      StrictMonoOn (fun x => x - selfRoomMap φ (D.e₀ i) (D.e₁ i) (D.e₂ i) z x) (Ioi 0))
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hfixed : ∀ i, RoomFixed G φ D v w i) (hfixed' : ∀ i, RoomFixed G φ D v w' i) :
    w = w' :=
  roomFixedPoints_unique_on G (roomUniqueOn_of_strictMono_sub hmono)
    hw hw' hfixed hfixed'

/-- A witness for the exact leaving distance to the terminal edge.  A room whose
leaving action goes directly to the edge has distance one. -/
structure RoomDepth {ι : Type*} (G : RoomGraph ι) (depth : ι → ℕ) : Prop where
  terminal : ∀ i, G.next i = none → depth i = 1
  next : ∀ i j, G.next i = some j → depth i = depth j + 1

/-- All room equations for a constant reading probability and one common discount. -/
def UniformRoomFixed {ι : Type*} (G : RoomGraph ι) (q δ v : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, selfRoomMap (constantProbability q) δ δ δ (outside G v w i) (w i) = w i

/-- The explicit value at leaving distance `depth i` from the edge. -/
noncomputable def branchingLadderValue {ι : Type*} (δ v : ℝ) (depth : ι → ℕ) (i : ι) : ℝ :=
  1 + (ladderSlope δ) ^ (depth i) * (v - 1)

/-- The explicit distance ladder satisfies every uniform branching-room equation. -/
theorem branchingLadderValue_uniformFixed {ι : Type*} (G : RoomGraph ι)
    (depth : ι → ℕ) (hdepth : RoomDepth G depth) {q δ v : ℝ} (hδ : δ ≤ 1) :
    UniformRoomFixed G q δ v (branchingLadderValue δ v depth) := by
  intro i
  rw [selfRoomMap_constantProbability_equal_eq]
  cases hnext : G.next i with
  | none =>
      have hi := hdepth.terminal i hnext
      simp only [outside, hnext, branchingLadderValue, hi, pow_one]
      unfold ladderSlope
      field_simp [(two_sub_pos hδ).ne']
  | some j =>
      have hi := hdepth.next i j hnext
      simp only [outside, hnext, branchingLadderValue, hi, pow_succ]
      unfold ladderSlope
      field_simp [(two_sub_pos hδ).ne']
      ring

/-- Uniform room maps are independent of their own-value argument, so any two
uniform solutions agree by rank induction. -/
theorem uniformRoomFixed_unique {ι : Type*} (G : RoomGraph ι) {q δ v : ℝ}
    {w w' : ι → ℝ} (hw : UniformRoomFixed G q δ v w)
    (hw' : UniformRoomFixed G q δ v w') : w = w' := by
  have key : ∀ n : ℕ, ∀ j : ι, G.rank j = n → w j = w' j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro j hj
        have h₁ := hw j
        have h₂ := hw' j
        rw [selfRoomMap_constantProbability_equal] at h₁ h₂
        cases hnext : G.next j with
        | none =>
            simp only [outside, hnext] at h₁ h₂
            exact h₁.symm.trans h₂
        | some k =>
            have hlt : G.rank k < n := by
              have h := G.rank_next_lt j k hnext
              omega
            have hk := ih (G.rank k) hlt k rfl
            simp only [outside, hnext] at h₁ h₂
            rw [hk] at h₁
            exact h₁.symm.trans h₂
  funext i
  exact key (G.rank i) i rfl

/-- Every uniform branching-room solution is the explicit distance ladder. -/
theorem eq_branchingLadderValue_of_uniformFixed {ι : Type*} (G : RoomGraph ι)
    (depth : ι → ℕ) (hdepth : RoomDepth G depth) {q δ v : ℝ} (hδ : δ ≤ 1)
    {w : ι → ℝ} (hw : UniformRoomFixed G q δ v w) :
    w = branchingLadderValue δ v depth :=
  uniformRoomFixed_unique G hw (branchingLadderValue_uniformFixed G depth hdepth hδ)

/-- Coordinate form of the ladder theorem, with the slope written explicitly. -/
theorem apply_eq_branchingLadderValue {ι : Type*} (G : RoomGraph ι)
    (depth : ι → ℕ) (hdepth : RoomDepth G depth) {q δ v : ℝ} (hδ : δ ≤ 1)
    {w : ι → ℝ} (hw : UniformRoomFixed G q δ v w) (i : ι) :
    w i = 1 + (δ / (2 - δ)) ^ (depth i) * (v - 1) := by
  rw [eq_branchingLadderValue_of_uniformFixed G depth hdepth hδ hw]
  rfl

/-- The successor function of the usual one-way chain with `n` rooms. -/
def chainNext {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

/-- The rank function of the usual one-way chain with `n` rooms. -/
def chainRank {n : ℕ} (i : Fin n) : ℕ := n - i.val

/-- The usual one-way chain with `n` rooms, regarded as a ranked room graph.
The separate edge of `GeneralChainLadder` is represented here by `next = none`. -/
def chainRoomGraph (n : ℕ) : RoomGraph (Fin n) where
  next := chainNext
  rank := chainRank
  rank_next_lt := by
    intro i j hnext
    by_cases hi : i.val + 1 < n
    · have hij : (⟨i.val + 1, hi⟩ : Fin n) = j := by
        simpa [chainNext, hi] using hnext
      subst j
      change n - (i.val + 1) < n - i.val
      have := i.isLt
      omega
    · simp [chainNext, hi] at hnext

/-- Exact edge distance in `chainRoomGraph`: the last room has distance one. -/
def chainRoomDepth (n : ℕ) (i : Fin n) : ℕ := n - i.val

/-- `chainRoomDepth` is an exact depth witness for `chainRoomGraph`. -/
theorem chainRoomDepth_isDepth (n : ℕ) : RoomDepth (chainRoomGraph n) (chainRoomDepth n) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases h : i.val + 1 < n
    · simp [chainRoomGraph, chainNext, h] at hi
    · dsimp [chainRoomDepth]
      have := i.isLt
      omega
  · intro i j hij
    by_cases h : i.val + 1 < n
    · have hj : (⟨i.val + 1, h⟩ : Fin n) = j := by
        simpa [chainRoomGraph, chainNext, h] using hij
      subst j
      dsimp [chainRoomDepth]
      omega
    · simp [chainRoomGraph, chainNext, h] at hij

/-- On rooms, the branching-graph ladder is definitionally the existing chain ladder. -/
theorem branchingLadderValue_chainRoomGraph (n : ℕ) (δ v : ℝ) (i : Fin n) :
    branchingLadderValue δ v (chainRoomDepth n) i = ladderValue n δ v i.castSucc := by
  rfl

/-- At two rooms, the upper coordinate is exactly the existing upper-chain value. -/
theorem branchingLadderValue_two_upper_half (v : ℝ) :
    branchingLadderValue halfChainDiscount v (chainRoomDepth 2) 0 = halfChainUpperValueAt v := by
  rw [branchingLadderValue_chainRoomGraph]
  exact ladder_two_upper v

/-- At two rooms, the lower coordinate is exactly the existing lower-chain value. -/
theorem branchingLadderValue_two_lower_half (v : ℝ) :
    branchingLadderValue halfChainDiscount v (chainRoomDepth 2) 1 = halfChainLowerValueAt v := by
  rw [branchingLadderValue_chainRoomGraph]
  exact ladder_two_lower v

/-- Equal discounts make the level-reading weight cancel for every reading law,
not only for a constant one. -/
theorem selfRoomMap_equal_discounts (φ : ℝ → ℝ) {δ outside value : ℝ} :
    selfRoomMap φ δ δ δ outside value = roomValueMap δ outside δ := by
  unfold selfRoomMap levelDiscount mixedDiscount
  rw [show φ (levelL 1 value) * δ + (1 - φ (levelL 1 value)) * δ = δ by ring]

/-- Two upper rooms leave to the common center room `2`; the center leaves to the edge. -/
def starNext (i : Fin 3) : Option (Fin 3) :=
  if i.val < 2 then some 2 else none

/-- Upper rooms have rank one and the center has rank zero. -/
def starRank (i : Fin 3) : ℕ := if i.val < 2 then 1 else 0

/-- A three-room star with a shared successor. -/
def starRoomGraph : RoomGraph (Fin 3) where
  next := starNext
  rank := starRank
  rank_next_lt := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [starNext, starRank] at h <;> norm_num [starRank]

/-- The leaving discount is `1/2` everywhere. -/
noncomputable def starE₀ (_i : Fin 3) : ℝ := 1 / 2

/-- The first staying discount is `1/2` upstairs and `4/5` at the center. -/
noncomputable def starE₁ (i : Fin 3) : ℝ := if i.val < 2 then 1 / 2 else 4 / 5

/-- The second staying discount is `1/2` upstairs and `2/5` at the center. -/
noncomputable def starE₂ (i : Fin 3) : ℝ := if i.val < 2 then 1 / 2 else 2 / 5

/-- Discounts realizing `twoFixedΦ` at the center and equal discounts upstairs. -/
noncomputable def starDiscounts : RoomDiscounts (Fin 3) where
  e₀ := starE₀
  e₁ := starE₁
  e₂ := starE₂
  e₀_pos := by intro i; norm_num [starE₀]
  e₀_le_one := by intro i; norm_num [starE₀]
  e₁_pos := by intro i; fin_cases i <;> norm_num [starE₁]
  e₁_le_one := by intro i; fin_cases i <;> norm_num [starE₁]
  e₂_pos := by intro i; fin_cases i <;> norm_num [starE₂]
  e₂_le_one := by intro i; fin_cases i <;> norm_num [starE₂]

/-- Both upper values are the same affine image of the center value `z`. -/
noncomputable def starValue (z : ℝ) (i : Fin 3) : ℝ :=
  if i.val < 2 then roomValueMap (1 / 2) z (1 / 2) else z

/-- A center fixed point extends uniquely to the two upper rooms. -/
theorem roomFixed_starValue {z : ℝ}
    (hz : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 z = z) (i : Fin 3) :
    RoomFixed starRoomGraph twoFixedΦ starDiscounts 2 (starValue z) i := by
  fin_cases i
  · norm_num [RoomFixed, IsFixedPt, outside, starRoomGraph, starNext, starDiscounts,
      starE₀, starE₁, starE₂, starValue, selfRoomMap_equal_discounts]
  · norm_num [RoomFixed, IsFixedPt, outside, starRoomGraph, starNext, starDiscounts,
      starE₀, starE₁, starE₂, starValue, selfRoomMap_equal_discounts]
  · simpa [RoomFixed, IsFixedPt, outside, starRoomGraph, starNext, starDiscounts,
      starE₀, starE₁, starE₂, starValue] using hz

/-- The star values are positive whenever the center value is positive. -/
theorem starValue_pos {z : ℝ} (hz : 0 < z) (i : Fin 3) : 0 < starValue z i := by
  have hmem := roomValueMap_mem_Icc (e₀ := (1 / 2 : ℝ)) (v := z) (e := (1 / 2 : ℝ))
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 < roomValueMap (1 / 2) z (1 / 2) := pos_of_mem_roomInterval hz hmem
  fin_cases i
  · simpa [starValue] using hp
  · simpa [starValue] using hp
  · simpa [starValue] using hz

/-- **Non-uniqueness on a branching star.**  The existing two positive fixed points
at the center give two distinct positive solutions of the whole three-room system. -/
theorem two_positive_branchingSolutions_twoFixedΦ :
    ∃ w w' : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
      (∀ i, RoomFixed starRoomGraph twoFixedΦ starDiscounts 2 w i) ∧
      (∀ i, RoomFixed starRoomGraph twoFixedΦ starDiscounts 2 w' i) ∧ w ≠ w' := by
  refine ⟨starValue fixedA, starValue fixedB, starValue_pos fixedA_pos,
    starValue_pos fixedB_pos, ?_, ?_, ?_⟩
  · intro i
    exact roomFixed_starValue selfRoomMap_twoFixedΦ_fixedA i
  · intro i
    exact roomFixed_starValue selfRoomMap_twoFixedΦ_fixedB i
  · intro h
    have hc : fixedA = fixedB := by
      simpa [starValue] using congrFun h 2
    exact fixedA_ne_fixedB hc

end SafeAgents.OpenHier.BranchingRankedRooms

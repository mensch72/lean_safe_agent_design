import Trial.Rules.EndlessChainGeneralRecursion

/-!
# Cutting a cyclic level-reading system at room zero

A cyclic vector on `Fin (n+1)` is identified with a one-way chain vector on
`Fin (n+2)` whose last (edge) coordinate is its first room coordinate. Solving
each room equation for its outside value also gives an explicit forward scalar
map around the cut. This file develops that reduction without choosing a
branch from the one-way existence theorem.
-/

namespace SafeAgents.OpenHier.CyclicCut

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.GeneralChainRecursion
open SafeAgents.WholeLow

/-- The successor on a nonempty finite cycle; the last room wraps to room zero. -/
def cyclicSucc {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  Fin.lastCases (motive := fun _ => Fin (n + 1)) 0 (fun j => j.succ) i

@[simp] theorem cyclicSucc_last {n : ℕ} : cyclicSucc (Fin.last n) = 0 := by
  simp [cyclicSucc]

@[simp] theorem cyclicSucc_castSucc {n : ℕ} (j : Fin n) :
    cyclicSucc j.castSucc = j.succ := by
  simp [cyclicSucc]

/-- The scalar fixed-point equations on a nonempty cycle. -/
def CyclicFixedPoints (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData (n + 1))
    (w : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, roomMap φ D i (w (cyclicSucc i)) (w i) = w i

/-- Regard a cyclic vector as a one-way chain vector by repeating room zero at
the additional edge coordinate. -/
noncomputable def cyclicValues {n : ℕ} (w : Fin (n + 1) → ℝ) : ChainValues (n + 1) :=
  Fin.snoc (α := fun _ => ℝ) w (w 0)

@[simp] theorem cyclicValues_room {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cyclicValues w (roomIndex i) = w i := by
  simp [cyclicValues, roomIndex]

@[simp] theorem cyclicValues_edge {n : ℕ} (w : Fin (n + 1) → ℝ) :
    cyclicValues w (edgeIndex (n + 1)) = w 0 := by
  simp [cyclicValues, edgeIndex]

@[simp] theorem cyclicValues_next {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cyclicValues w (nextIndex i) = w (cyclicSucc i) := by
  refine Fin.lastCases
    (motive := fun i => cyclicValues w (nextIndex i) = w (cyclicSucc i)) ?_ ?_ i
  · change cyclicValues w (Fin.last n).succ = w (cyclicSucc (Fin.last n))
    rw [Fin.succ_last]
    change cyclicValues w (edgeIndex (n + 1)) = w (cyclicSucc (Fin.last n))
    rw [cyclicValues_edge, cyclicSucc_last]
  · intro j
    change cyclicValues w j.castSucc.succ = w (cyclicSucc j.castSucc)
    rw [Fin.succ_castSucc]
    change cyclicValues w (roomIndex j.succ) = w (cyclicSucc j.castSucc)
    rw [cyclicValues_room, cyclicSucc_castSucc]

/-- The room coordinates of a one-way chain vector. -/
def cutRooms {n : ℕ} (z : ChainValues (n + 1)) : Fin (n + 1) → ℝ :=
  fun i => z (roomIndex i)

@[simp] theorem cutRooms_cyclicValues {n : ℕ} (w : Fin (n + 1) → ℝ) :
    cutRooms (cyclicValues w) = w := by
  funext i
  exact cyclicValues_room w i

/-- A one-way chain vector whose prescribed edge value is its first room value. -/
def IsCyclicCut (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData (n + 1))
    (z : ChainValues (n + 1)) : Prop :=
  NestedFixedPoints φ D (z (roomIndex 0)) z

/-- Cyclic fixed points are exactly one-way nested fixed points with the edge
identified with room zero. -/
theorem isCyclicCut_cyclicValues_iff (φ : ℝ → ℝ) {n : ℕ}
    (D : GeneralChainData (n + 1)) (w : Fin (n + 1) → ℝ) :
    IsCyclicCut φ D (cyclicValues w) ↔ CyclicFixedPoints φ D w := by
  rw [IsCyclicCut, cyclicValues_room]
  constructor
  · intro h i
    have hi := h.2 i
    simpa only [cyclicValues_next, cyclicValues_room] using hi
  · intro h
    constructor
    · exact cyclicValues_edge w
    · intro i
      simpa only [cyclicValues_next, cyclicValues_room] using h i

/-- Repeating the first room at the edge recovers a cyclic cut vector. -/
theorem cyclicValues_cutRooms_of_isCyclicCut (φ : ℝ → ℝ) {n : ℕ}
    {D : GeneralChainData (n + 1)} {z : ChainValues (n + 1)}
    (hz : IsCyclicCut φ D z) : cyclicValues (cutRooms z) = z := by
  funext j
  refine Fin.lastCases (motive := fun j => cyclicValues (cutRooms z) j = z j) ?_ ?_ j
  · change cyclicValues (cutRooms z) (edgeIndex (n + 1)) = z (edgeIndex (n + 1))
    rw [cyclicValues_edge]
    exact hz.1.symm
  · intro i
    change cyclicValues (cutRooms z) (roomIndex i) = z (roomIndex i)
    exact cyclicValues_room (cutRooms z) i

/-- Room coordinates of a cyclic cut satisfy the cyclic scalar equations. -/
theorem cyclicFixedPoints_cutRooms_of_isCyclicCut (φ : ℝ → ℝ) {n : ℕ}
    {D : GeneralChainData (n + 1)} {z : ChainValues (n + 1)}
    (hz : IsCyclicCut φ D z) : CyclicFixedPoints φ D (cutRooms z) := by
  apply (isCyclicCut_cyclicValues_iff φ D (cutRooms z)).1
  rw [cyclicValues_cutRooms_of_isCyclicCut φ hz]
  exact hz

/-- Positivity is preserved when room zero is repeated at the edge. -/
theorem positive_cyclicValues {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) : PositiveValues (cyclicValues w) := by
  intro j
  refine Fin.lastCases (motive := fun j => 0 < cyclicValues w j) ?_ ?_ j
  · change 0 < cyclicValues w (edgeIndex (n + 1))
    rw [cyclicValues_edge]
    exact hw 0
  · intro i
    change 0 < cyclicValues w (roomIndex i)
    rw [cyclicValues_room]
    exact hw i

/-- The constant-one vector is always a positive cyclic fixed point. In
particular, cyclic scalar existence needs no continuity or contraction hypothesis. -/
theorem cyclicFixedPoints_one (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData (n + 1)) :
    CyclicFixedPoints φ D (fun _ => 1) := by
  intro i
  simp [roomMap, selfRoomMap, roomValueMap]

theorem exists_positive_cyclicFixedPoints (φ : ℝ → ℝ) {n : ℕ}
    (D : GeneralChainData (n + 1)) :
    ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 < w i) ∧ CyclicFixedPoints φ D w := by
  exact ⟨fun _ => 1, fun _ => zero_lt_one, cyclicFixedPoints_one φ D⟩

/-- Solve a room equation explicitly for its outside value. -/
noncomputable def nextValue (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n)
    (i : Fin n) (own : ℝ) : ℝ :=
  1 + (own - 1) *
    (2 - levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i)) own) /
    expFactor 1 (D.d₀ i)

/-- The fractional room equation and the explicit forward equation are equivalent. -/
theorem roomMap_eq_iff_nextValue (φ : ℝ → ℝ) {n : ℕ} {D : GeneralChainData n}
    {i : Fin n} {outside own : ℝ} (he₀ : expFactor 1 (D.d₀ i) ≠ 0)
    (hden : 2 - levelDiscount φ (expFactor 1 (D.d₁ i)) (expFactor 1 (D.d₂ i)) own ≠ 0) :
    roomMap φ D i outside own = own ↔ nextValue φ D i own = outside := by
  unfold roomMap nextValue selfRoomMap roomValueMap
  field_simp [he₀, hden]
  constructor <;> intro h <;> linear_combination -h

/-- The explicit forward map obtained by traversing all rooms of a one-way chain.
For `n+1` rooms, its value is the edge value generated from the first room value. -/
noncomputable def cutMap (φ : ℝ → ℝ) : {n : ℕ} → GeneralChainData n → ℝ → ℝ
  | 0, _, x => x
  | n + 1, D, x => nextValue φ D (Fin.last n) (cutMap φ D.initial x)

/-- All chain values generated by the explicit forward map from a first room value. -/
noncomputable def cutValues (φ : ℝ → ℝ) : {n : ℕ} → GeneralChainData n → ℝ → ChainValues n
  | 0, _, x => fun _ => x
  | n + 1, D, x => Fin.snoc (α := fun _ => ℝ) (cutValues φ D.initial x) (cutMap φ D x)

@[simp] theorem cutValues_edge (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n) (x : ℝ) :
    cutValues φ D x (edgeIndex n) = cutMap φ D x := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [cutValues.eq_2]
      simpa only [edgeIndex] using
        (Fin.snoc_last (α := fun _ => ℝ) (cutMap φ D x) (cutValues φ D.initial x))

@[simp] theorem cutValues_zero (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n) (x : ℝ) :
    cutValues φ D x 0 = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [cutValues.eq_2]
      have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := by
        apply Fin.ext
        rfl
      rw [hzero, Fin.snoc_castSucc]
      exact ih D.initial

@[simp] theorem cutValues_first (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData (n + 1))
    (x : ℝ) : cutValues φ D x (roomIndex 0) = x := by
  have hzero : roomIndex (0 : Fin (n + 1)) = (0 : Fin (n + 2)) := by
    apply Fin.ext
    rfl
  rw [hzero]
  exact cutValues_zero φ D x

/-- The forward form of all room equations in a one-way chain. -/
def ForwardNestedFixedPoints (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n)
    (z : ChainValues n) : Prop :=
  ∀ i : Fin n, z (nextIndex i) = nextValue φ D i (z (roomIndex i))

@[simp] theorem cutValues_lastRoom (φ : ℝ → ℝ) {n : ℕ}
    (D : GeneralChainData (n + 1)) (x : ℝ) :
    cutValues φ D x (roomIndex (Fin.last n)) = cutMap φ D.initial x := by
  rw [cutValues.eq_2]
  change Fin.snoc (α := fun _ => ℝ) (cutValues φ D.initial x) (cutMap φ D x)
    (Fin.last n).castSucc = cutMap φ D.initial x
  rw [Fin.snoc_castSucc]
  simpa only [edgeIndex] using cutValues_edge φ D.initial x

@[simp] theorem cutValues_castRoom (φ : ℝ → ℝ) {n : ℕ}
    (D : GeneralChainData (n + 1)) (x : ℝ) (i : Fin n) :
    cutValues φ D x (roomIndex i.castSucc) = cutValues φ D.initial x (roomIndex i) := by
  rw [cutValues.eq_2]
  change Fin.snoc (α := fun _ => ℝ) (cutValues φ D.initial x) (cutMap φ D x)
    (i.castSucc).castSucc = cutValues φ D.initial x (roomIndex i)
  rw [Fin.snoc_castSucc]
  rfl

@[simp] theorem cutValues_castNext (φ : ℝ → ℝ) {n : ℕ}
    (D : GeneralChainData (n + 1)) (x : ℝ) (i : Fin n) :
    cutValues φ D x (nextIndex i.castSucc) = cutValues φ D.initial x (nextIndex i) := by
  rw [cutValues.eq_2]
  change Fin.snoc (α := fun _ => ℝ) (cutValues φ D.initial x) (cutMap φ D x)
    (i.castSucc).succ = cutValues φ D.initial x (nextIndex i)
  rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  rfl

/-- The generated chain values satisfy every explicit forward room equation. -/
theorem cutValues_forward (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n) (x : ℝ) :
    ForwardNestedFixedPoints φ D (cutValues φ D x) := by
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      intro i
      refine Fin.lastCases
        (motive := fun i => cutValues φ D x (nextIndex i) =
          nextValue φ D i (cutValues φ D x (roomIndex i))) ?_ ?_ i
      · have hnext : nextIndex (Fin.last n) = edgeIndex (n + 1) := by
          apply Fin.ext
          rfl
        rw [hnext, cutValues_edge, cutValues_lastRoom]
        exact cutMap.eq_2 φ x n D
      · intro j
        rw [cutValues_castNext, cutValues_castRoom]
        have h := ih D.initial j
        rw [show nextValue φ D.initial j = nextValue φ D j.castSucc from rfl] at h
        exact h

end SafeAgents.OpenHier.CyclicCut

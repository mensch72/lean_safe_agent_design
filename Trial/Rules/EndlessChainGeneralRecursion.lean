import Trial.Rules.EndlessLevelReadingKernel

/-!
# Backward recursion for an arbitrary finite one-way chain

This file isolates the scalar content of a finite level-reading chain.  Rooms are
indexed by `Fin n`; the value function has one additional coordinate `Fin.last n`
for the edge.  Room `i` reads its own value and leaves to `i.succ`.  Existence is
proved by peeling off the last room and applying the one-room intermediate-value
theorem backwards.  Uniqueness uses `Fin.reverseInduction` directly.
-/

namespace SafeAgents.OpenHier.GeneralChainRecursion

open Set Function Topology
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.WholeLow

/-- The three duration laws at each room of a finite chain. -/
structure GeneralChainData (n : ℕ) where
  d₀ : Fin n → ℝ
  d₁ : Fin n → ℝ
  d₂ : Fin n → ℝ

namespace GeneralChainData

/-- The initial segment obtained by deleting the last room. -/
def initial {n : ℕ} (D : GeneralChainData (n + 1)) : GeneralChainData n where
  d₀ i := D.d₀ i.castSucc
  d₁ i := D.d₁ i.castSucc
  d₂ i := D.d₂ i.castSucc

/-- All duration laws are positive. -/
def Positive {n : ℕ} (D : GeneralChainData n) : Prop :=
  ∀ i, 0 < D.d₀ i ∧ 0 < D.d₁ i ∧ 0 < D.d₂ i

theorem positive_initial {n : ℕ} {D : GeneralChainData (n + 1)} (hD : D.Positive) :
    D.initial.Positive := by
  intro i
  exact hD i.castSucc

/-- The chain all of whose duration laws are equal to `d`. -/
def uniform (n : ℕ) (d : ℝ) : GeneralChainData n where
  d₀ _ := d
  d₁ _ := d
  d₂ _ := d

theorem uniform_positive {n : ℕ} {d : ℝ} (hd : 0 < d) :
    (uniform n d).Positive := by
  intro i
  exact ⟨hd, hd, hd⟩

end GeneralChainData

/-- Values at the `n` rooms and at the edge. -/
abbrev ChainValues (n : ℕ) := Fin (n + 1) → ℝ

/-- The coordinate of room `i` in the value function. -/
def roomIndex {n : ℕ} (i : Fin n) : Fin (n + 1) := i.castSucc

/-- The coordinate reached by the leaving action in room `i`. -/
def nextIndex {n : ℕ} (i : Fin n) : Fin (n + 1) := i.succ

/-- The edge coordinate. -/
def edgeIndex (n : ℕ) : Fin (n + 1) := Fin.last n

@[simp] theorem roomIndex_val {n : ℕ} (i : Fin n) : (roomIndex i).val = i.val := rfl
@[simp] theorem nextIndex_val {n : ℕ} (i : Fin n) : (nextIndex i).val = i.val + 1 := rfl
@[simp] theorem edgeIndex_val (n : ℕ) : (edgeIndex n).val = n := rfl

/-- The one-room scalar map instantiated at room `i`. -/
noncomputable def roomMap (φ : ℝ → ℝ) {n : ℕ} (D : GeneralChainData n)
    (i : Fin n) (outside value : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 (D.d₀ i)) (expFactor 1 (D.d₁ i))
    (expFactor 1 (D.d₂ i)) outside value

/-- The edge equation and all room-local self-reading fixed-point equations. -/
def NestedFixedPoints {n : ℕ} (φ : ℝ → ℝ) (D : GeneralChainData n)
    (v : ℝ) (w : ChainValues n) : Prop :=
  w (edgeIndex n) = v ∧
    ∀ i : Fin n, roomMap φ D i (w (nextIndex i)) (w (roomIndex i)) = w (roomIndex i)

/-- Strict positivity at every room and at the edge. -/
def PositiveValues {n : ℕ} (w : ChainValues n) : Prop := ∀ i, 0 < w i

/-- **Backward-existence for the scalar finite chain.**  The last room is solved
first; its value becomes the edge value for the initial segment. -/
theorem exists_nestedFixedPoints {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∀ (n : ℕ) (D : GeneralChainData n) (v : ℝ), 0 < v → D.Positive →
      ∃ w : ChainValues n, PositiveValues w ∧ NestedFixedPoints φ D v w := by
  intro n
  induction n with
  | zero =>
      intro D v hv hD
      refine ⟨fun _ => v, ?_, ?_⟩
      · intro i
        exact hv
      · constructor
        · rfl
        · intro i
          exact Fin.elim0 i
  | succ n ih =>
      intro D v hv hD
      obtain ⟨wLast, hwLastMem, hLast⟩ :=
        selfRoomMap_exists_fixedPoint (φ := φ)
          (e₀ := expFactor 1 (D.d₀ (Fin.last n)))
          (e₁ := expFactor 1 (D.d₁ (Fin.last n)))
          (e₂ := expFactor 1 (D.d₂ (Fin.last n))) (v := v)
          hφc hφ hv (expFactor_pos _ _) (expFactor_one_le_one (hD (Fin.last n)).1.le)
          (expFactor_pos _ _) (expFactor_one_le_one (hD (Fin.last n)).2.1.le)
          (expFactor_pos _ _) (expFactor_one_le_one (hD (Fin.last n)).2.2.le)
      have hwLast : 0 < wLast := (lt_min zero_lt_one hv).trans_le hwLastMem.1
      obtain ⟨wPrefix, hwPrefixPos, hPrefixNested⟩ :=
        ih D.initial wLast hwLast (GeneralChainData.positive_initial hD)
      let w : ChainValues (n + 1) := Fin.snoc (α := fun _ => ℝ) wPrefix v
      have hPrefixLast : wPrefix (Fin.last n) = wLast := hPrefixNested.1
      have hwLastEdge : w (Fin.last (n + 1)) = v := by
        dsimp only [w]
        exact Fin.snoc_last (α := fun _ => ℝ) _ _
      have hwCast (i : Fin (n + 1)) : w i.castSucc = wPrefix i := by
        dsimp only [w]
        exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      have hwNextLast : w (Fin.last n).succ = v := by
        rw [Fin.succ_last]
        exact hwLastEdge
      have hwRoomLast : w (Fin.last n).castSucc = wLast := by
        rw [hwCast, hPrefixLast]
      refine ⟨w, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [hwLastEdge]
          exact hv
        · rw [hwCast]
          exact hwPrefixPos i
      · constructor
        · change w (Fin.last (n + 1)) = v
          exact hwLastEdge
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change roomMap φ D (Fin.last n) (w (Fin.last n).succ)
              (w (Fin.last n).castSucc) = w (Fin.last n).castSucc
            rw [hwNextLast, hwRoomLast]
            simpa only [roomMap] using hLast.eq
          · change roomMap φ D j.castSucc (w j.castSucc.succ)
              (w j.castSucc.castSucc) = w j.castSucc.castSucc
            have hwNextCast : w j.castSucc.succ = wPrefix j.succ := by
              rw [Fin.succ_castSucc]
              exact hwCast j.succ
            have hwRoomCast : w j.castSucc.castSucc = wPrefix j.castSucc :=
              hwCast j.castSucc
            rw [hwNextCast, hwRoomCast]
            simpa only [roomMap, GeneralChainData.initial, roomIndex, nextIndex] using
              hPrefixNested.2 j

/-- A room-local uniqueness hypothesis, uniform in the positive outside value. -/
def RoomUnique {n : ℕ} (φ : ℝ → ℝ) (D : GeneralChainData n) : Prop :=
  ∀ (i : Fin n) (z x y : ℝ), 0 < z → 0 < x → 0 < y →
    roomMap φ D i z x = x → roomMap φ D i z y = y → x = y

/-- **Backward uniqueness for positive nested scalar solutions.** -/
theorem nestedFixedPoints_unique {n : ℕ} {φ : ℝ → ℝ} {D : GeneralChainData n}
    {v : ℝ} {w w' : ChainValues n} (hunique : RoomUnique φ D)
    (hw : PositiveValues w) (hw' : PositiveValues w')
    (hfixed : NestedFixedPoints φ D v w) (hfixed' : NestedFixedPoints φ D v w') :
    w = w' := by
  funext j
  induction j using Fin.reverseInduction with
  | last => exact hfixed.1.trans hfixed'.1.symm
  | cast i ih =>
      apply hunique i (w (nextIndex i)) (w (roomIndex i)) (w' (roomIndex i))
        (hw _) (hw _) (hw' _)
      · exact hfixed.2 i
      · have hnext : w (nextIndex i) = w' (nextIndex i) := ih
        rw [hnext]
        exact hfixed'.2 i

/-- A common contraction bound at every room and every outside value gives
room-local uniqueness. -/
theorem roomUnique_of_contractionOn {n : ℕ} {φ : ℝ → ℝ} {D : GeneralChainData n}
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : Fin n) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (roomMap φ D i z x) (roomMap φ D i z y) ≤ K * dist x y) :
    RoomUnique φ D := by
  intro i z x y hz hx hy hfix hfix'
  exact fixedPoint_unique_of_contractionOn hK0 hK1 (hcontract i z) hx hy hfix hfix'

/-- Strict monotonicity of `x - roomMap … x` at every room gives room-local
uniqueness. -/
theorem roomUnique_of_strictMono_sub {n : ℕ} {φ : ℝ → ℝ} {D : GeneralChainData n}
    (hmono : ∀ (i : Fin n) (z : ℝ),
      StrictMonoOn (fun x => x - roomMap φ D i z x) (Ioi (0 : ℝ))) :
    RoomUnique φ D := by
  intro i z x y hz hx hy hfix hfix'
  exact fixedPoint_unique_of_strictMono_sub (hmono i z) hx hy hfix hfix'

/-- Contraction at every room gives uniqueness of the whole positive value
family, including the edge. -/
theorem nestedFixedPoints_unique_of_contractionOn {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainData n} {v : ℝ} {w w' : ChainValues n} {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : Fin n) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (roomMap φ D i z x) (roomMap φ D i z y) ≤ K * dist x y)
    (hw : PositiveValues w) (hw' : PositiveValues w')
    (hfixed : NestedFixedPoints φ D v w) (hfixed' : NestedFixedPoints φ D v w') :
    w = w' :=
  nestedFixedPoints_unique (roomUnique_of_contractionOn hK0 hK1 hcontract)
    hw hw' hfixed hfixed'

/-- Strict monotonicity at every room gives uniqueness of the whole positive
value family, including the edge. -/
theorem nestedFixedPoints_unique_of_strictMono_sub {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainData n} {v : ℝ} {w w' : ChainValues n}
    (hmono : ∀ (i : Fin n) (z : ℝ),
      StrictMonoOn (fun x => x - roomMap φ D i z x) (Ioi (0 : ℝ)))
    (hw : PositiveValues w) (hw' : PositiveValues w')
    (hfixed : NestedFixedPoints φ D v w) (hfixed' : NestedFixedPoints φ D v w') :
    w = w' :=
  nestedFixedPoints_unique (roomUnique_of_strictMono_sub hmono) hw hw' hfixed hfixed'

/-- Canonical scalar levels associated with positive chain values. -/
noncomputable def canonicalLevelsN {n : ℕ} (w : ChainValues n) : ChainValues n :=
  fun i => levelL 1 (w i)

/-- Low values of a scalar level family at unit metric. -/
noncomputable def lowValuesN {n : ℕ} (L : ChainValues n) : ChainValues n :=
  fun i => lowOf 1 (L i)

theorem lowValuesN_canonicalLevelsN {n : ℕ} {w : ChainValues n}
    (hw : PositiveValues w) : lowValuesN (canonicalLevelsN w) = w := by
  funext i
  exact lowOf_levelL one_ne_zero (hw i)

theorem canonicalLevelsN_inj {n : ℕ} {L L' : ChainValues n}
    (h : lowValuesN L = lowValuesN L') : L = L' := by
  funext i
  exact lowOf_inj one_ne_zero (congrFun h i)

/-- Existence of a canonical positive scalar solution and its levels. -/
theorem exists_canonicalScalarSolution {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (n : ℕ) (D : GeneralChainData n)
    (v : ℝ) (hv : 0 < v) (hD : D.Positive) :
    ∃ w L : ChainValues n, PositiveValues w ∧ NestedFixedPoints φ D v w ∧
      L = canonicalLevelsN w ∧ lowValuesN L = w := by
  obtain ⟨w, hw, hfixed⟩ := exists_nestedFixedPoints hφc hφ n D v hv hD
  exact ⟨w, canonicalLevelsN w, hw, hfixed, rfl, lowValuesN_canonicalLevelsN hw⟩

end SafeAgents.OpenHier.GeneralChainRecursion

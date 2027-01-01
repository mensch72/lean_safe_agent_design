import Trial.Rules.EndlessSelfReferentialMoveLaws
import Mathlib

/-!
# Relabelling symmetry for branching level-reading rooms

A room graph has one outgoing successor per room.  Branching is represented by
several rooms having the same successor.  The rank field is a termination
certificate; it plays no role in the scalar equations or in their transport.

An isomorphism of room systems preserves the successor relation, the level-reading
map, all three discounts, and the terminal edge value.  Consequently it transports
solutions.  For an automorphism, uniqueness of the solution therefore forces its
values to be constant on orbits.  The final section exhibits the swap of the two
leaves of a three-room star.
-/

namespace SafeAgents.OpenHier.BranchingSymmetry

open Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws

universe u u'

/-- A finite or infinite room graph with a rank certificate for acyclicity.  When
`ι` is finite this is a finite branching graph; several `i` may have the same
successor. -/
structure RoomGraph (ι : Type u) where
  next : ι → Option ι
  rank : ι → ℕ
  rank_next : ∀ i j, next i = some j → rank j < rank i

/-- All scalar parameters of a level-reading room system. -/
structure RoomSystem (ι : Type u) where
  graph : RoomGraph ι
  φ : ℝ → ℝ
  e₀ : ι → ℝ
  e₁ : ι → ℝ
  e₂ : ι → ℝ
  edgeValue : ℝ

/-- The value outside room `i`: its successor value, or the terminal edge value. -/
def RoomSystem.outside {ι : Type u} (S : RoomSystem ι) (w : ι → ℝ) (i : ι) : ℝ :=
  match S.graph.next i with
  | some j => w j
  | none => S.edgeValue

/-- The room-local fixed-point system on a branching graph. -/
def RoomSystem.IsSolution {ι : Type u} (S : RoomSystem ι) (w : ι → ℝ) : Prop :=
  ∀ i, selfRoomMap S.φ (S.e₀ i) (S.e₁ i) (S.e₂ i) (S.outside w i) (w i) = w i

/-- Any two room-local solutions coincide. -/
def RoomSystem.UniqueSolution {ι : Type u} (S : RoomSystem ι) : Prop :=
  ∀ {w₁ w₂ : ι → ℝ}, S.IsSolution w₁ → S.IsSolution w₂ → w₁ = w₂

/-- A relabelling between room systems.  Rank is only an acyclicity certificate,
so it need not be preserved; all data occurring in the scalar equations are. -/
structure RoomSystemIso {ι : Type u} {κ : Type u'}
    (S : RoomSystem ι) (T : RoomSystem κ) where
  toEquiv : ι ≃ κ
  next_map : ∀ i, T.graph.next (toEquiv i) = (S.graph.next i).map toEquiv
  phi_eq : T.φ = S.φ
  e₀_map : ∀ i, T.e₀ (toEquiv i) = S.e₀ i
  e₁_map : ∀ i, T.e₁ (toEquiv i) = S.e₁ i
  e₂_map : ∀ i, T.e₂ (toEquiv i) = S.e₂ i
  edgeValue_eq : T.edgeValue = S.edgeValue

/-- A system is homogeneous when any room can be relabelled to any other. -/
def RoomSystem.IsHomogeneous {ι : Type u} (S : RoomSystem ι) : Prop :=
  ∀ i j, ∃ σ : RoomSystemIso S S, σ.toEquiv i = j

/-- The outside value commutes with a relabelling. -/
theorem RoomSystemIso.outside_map {ι : Type u} {κ : Type u'}
    {S : RoomSystem ι} {T : RoomSystem κ} (σ : RoomSystemIso S T)
    (w : κ → ℝ) (i : ι) :
    T.outside w (σ.toEquiv i) = S.outside (w ∘ σ.toEquiv) i := by
  cases hnext : S.graph.next i with
  | none =>
      have h := σ.next_map i
      simp [hnext] at h
      simp [RoomSystem.outside, hnext, h, σ.edgeValue_eq]
  | some j =>
      have h := σ.next_map i
      simp [hnext] at h
      simp [RoomSystem.outside, hnext, h, Function.comp_apply]

/-- Pulling a solution back along an isomorphism gives a solution. -/
theorem RoomSystemIso.isSolution_comp {ι : Type u} {κ : Type u'}
    {S : RoomSystem ι} {T : RoomSystem κ} (σ : RoomSystemIso S T)
    {w : κ → ℝ} (hw : T.IsSolution w) : S.IsSolution (w ∘ σ.toEquiv) := by
  intro i
  have h := hw (σ.toEquiv i)
  rw [σ.outside_map w i] at h
  simpa only [Function.comp_apply, σ.phi_eq, σ.e₀_map, σ.e₁_map, σ.e₂_map] using h

/-- A unique solution is invariant under every automorphism of its room system. -/
theorem RoomSystem.IsSolution.apply_automorphism {ι : Type u}
    {S : RoomSystem ι} {w : ι → ℝ} (hw : S.IsSolution w)
    (hu : S.UniqueSolution) (σ : RoomSystemIso S S) (i : ι) :
    w (σ.toEquiv i) = w i := by
  have htransport : S.IsSolution (w ∘ σ.toEquiv) := σ.isSolution_comp hw
  have heq : w ∘ σ.toEquiv = w := hu htransport hw
  simpa only [Function.comp_apply] using congrFun heq i

/-- In a homogeneous system, a unique solution has the same value at every room. -/
theorem RoomSystem.IsSolution.eq_of_homogeneous {ι : Type u}
    {S : RoomSystem ι} {w : ι → ℝ} (hw : S.IsSolution w)
    (hu : S.UniqueSolution) (hhom : S.IsHomogeneous) (i j : ι) :
    w i = w j := by
  obtain ⟨σ, hσ⟩ := hhom i j
  have h := hw.apply_automorphism hu σ i
  rw [hσ] at h
  exact h.symm

/-- Equivalently, a unique solution on a homogeneous system is a constant function. -/
theorem RoomSystem.IsSolution.eq_const_of_homogeneous {ι : Type u}
    {S : RoomSystem ι} {w : ι → ℝ} (hw : S.IsSolution w)
    (hu : S.UniqueSolution) (hhom : S.IsHomogeneous) (i₀ : ι) :
    w = fun _ => w i₀ := by
  funext i
  exact hw.eq_of_homogeneous hu hhom i i₀

/-! ### The two leaves of a three-room star can be swapped -/

/-- Rooms `0` and `1` both lead to room `2`, which leads to the terminal edge. -/
def starGraph : RoomGraph (Fin 3) where
  next i := if i = 2 then none else some 2
  rank i := if i = 2 then 0 else 1
  rank_next := by decide

/-- A star with the same level-reading map, discounts, and edge value at every room. -/
def starSystem (φ : ℝ → ℝ) (e₀ e₁ e₂ v : ℝ) : RoomSystem (Fin 3) where
  graph := starGraph
  φ := φ
  e₀ _ := e₀
  e₁ _ := e₁
  e₂ _ := e₂
  edgeValue := v

/-- The automorphism exchanging the two leaves and fixing the central room. -/
def starSwap (φ : ℝ → ℝ) (e₀ e₁ e₂ v : ℝ) :
    RoomSystemIso (starSystem φ e₀ e₁ e₂ v) (starSystem φ e₀ e₁ e₂ v) where
  toEquiv := Equiv.swap 0 1
  next_map := by
    intro i
    fin_cases i <;> rfl
  phi_eq := rfl
  e₀_map := by intro i; rfl
  e₁_map := by intro i; rfl
  e₂_map := by intro i; rfl
  edgeValue_eq := rfl

/-- Uniqueness on the uniform star forces the two leaf values to agree. -/
theorem star_isSolution_leaf_eq {φ : ℝ → ℝ} {e₀ e₁ e₂ v : ℝ} {w : Fin 3 → ℝ}
    (hw : (starSystem φ e₀ e₁ e₂ v).IsSolution w)
    (hu : (starSystem φ e₀ e₁ e₂ v).UniqueSolution) :
    w 0 = w 1 := by
  have h := hw.apply_automorphism hu (starSwap φ e₀ e₁ e₂ v) 0
  change w (Equiv.swap (0 : Fin 3) (1 : Fin 3) 0) = w 0 at h
  rw [Equiv.swap_apply_left] at h
  exact h.symm

end SafeAgents.OpenHier.BranchingSymmetry

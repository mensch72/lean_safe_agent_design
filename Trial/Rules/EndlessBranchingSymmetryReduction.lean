import Trial.Rules.EndlessBranchingSymmetry
import Trial.Rules.EndlessBranchingRankedRooms
import Trial.Rules.EndlessBranchingDynamics

/-!
# Symmetry reduction for layered branching stars

The two upper rooms of the ranked three-room star can be swapped even when the
center has different discounts.  Under equal staying discounts in each layer,
the resulting scalar equations are affine and have an explicit two-slope solution.
-/

namespace SafeAgents.OpenHier.BranchingSymmetryReduction

open Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingSymmetry
open SafeAgents.OpenHier.BranchingDynamics

variable {ι κ : Type*} {S : RoomSystem ι} {T : RoomSystem κ}

/-- The inverse of a relabelling of room systems. -/
def roomSystemIsoSymm (σ : RoomSystemIso S T) : RoomSystemIso T S where
  toEquiv := σ.toEquiv.symm
  next_map := by
    intro j
    have h := σ.next_map (σ.toEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at h
    cases hs : S.graph.next (σ.toEquiv.symm j) with
    | none =>
        have ht : T.graph.next j = none := by simpa [hs] using h
        rw [ht]
        rfl
    | some i =>
        have ht : T.graph.next j = some (σ.toEquiv i) := by simpa [hs] using h
        rw [ht]
        simp
  phi_eq := σ.phi_eq.symm
  e₀_map := by
    intro j
    have h := σ.e₀_map (σ.toEquiv.symm j)
    simpa using h.symm
  e₁_map := by
    intro j
    have h := σ.e₁_map (σ.toEquiv.symm j)
    simpa using h.symm
  e₂_map := by
    intro j
    have h := σ.e₂_map (σ.toEquiv.symm j)
    simpa using h.symm
  edgeValue_eq := σ.edgeValue_eq.symm

/-- Push a solution forward along a relabelling (the existing API pulls back). -/
theorem roomSystemIso_isSolution_map (σ : RoomSystemIso S T)
    {w : ι → ℝ} (hw : S.IsSolution w) :
    T.IsSolution (w ∘ σ.toEquiv.symm) := by
  exact (roomSystemIsoSymm σ).isSolution_comp hw

/-- Uniqueness of solutions transports across a relabelling. -/
theorem roomSystemIso_uniqueSolution (σ : RoomSystemIso S T)
    (hu : S.UniqueSolution) : T.UniqueSolution := by
  intro w₁ w₂ hw₁ hw₂
  have h := hu (σ.isSolution_comp hw₁) (σ.isSolution_comp hw₂)
  funext j
  have hj := congrFun h (σ.toEquiv.symm j)
  simpa [Function.comp_apply] using hj

/-- Existence of a solution transports across a relabelling. -/
theorem roomSystemIso_exists_isSolution (σ : RoomSystemIso S T)
    (h : ∃ w, S.IsSolution w) : ∃ w, T.IsSolution w := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w ∘ σ.toEquiv.symm, roomSystemIso_isSolution_map σ hw⟩

/-- The ranked three-room star, viewed as a symmetry `RoomSystem` graph. -/
def rankedStarGraph : RoomGraph (Fin 3) where
  next := SafeAgents.OpenHier.BranchingRankedRooms.starNext
  rank := SafeAgents.OpenHier.BranchingRankedRooms.starRank
  rank_next := by
    intro i j h
    exact SafeAgents.OpenHier.BranchingRankedRooms.starRoomGraph.rank_next_lt i j h

/-- A three-room star with separate discounts in its upper layer and at its center. -/
def layeredStarSystem (φ : ℝ → ℝ)
    (e₀U e₁U e₂U e₀C e₁C e₂C v : ℝ) : RoomSystem (Fin 3) where
  graph := rankedStarGraph
  φ := φ
  e₀ i := if i = 2 then e₀C else e₀U
  e₁ i := if i = 2 then e₁C else e₁U
  e₂ i := if i = 2 then e₂C else e₂U
  edgeValue := v

/-- Swapping the upper rooms is an automorphism, independently of the center data. -/
def layeredStarSwap (φ : ℝ → ℝ)
    (e₀U e₁U e₂U e₀C e₁C e₂C v : ℝ) :
    RoomSystemIso (layeredStarSystem φ e₀U e₁U e₂U e₀C e₁C e₂C v)
      (layeredStarSystem φ e₀U e₁U e₂U e₀C e₁C e₂C v) where
  toEquiv := Equiv.swap 0 1
  next_map := by
    intro i
    fin_cases i <;> rfl
  phi_eq := rfl
  e₀_map := by
    intro i
    fin_cases i <;> rfl
  e₁_map := by
    intro i
    fin_cases i <;> rfl
  e₂_map := by
    intro i
    fin_cases i <;> rfl
  edgeValue_eq := rfl

/-- A unique layered-star solution is constant on the upper-room orbit. -/
theorem layeredStar_isSolution_leaf_eq {φ : ℝ → ℝ}
    {e₀U e₁U e₂U e₀C e₁C e₂C v : ℝ} {w : Fin 3 → ℝ}
    (hw : (layeredStarSystem φ e₀U e₁U e₂U e₀C e₁C e₂C v).IsSolution w)
    (hu : (layeredStarSystem φ e₀U e₁U e₂U e₀C e₁C e₂C v).UniqueSolution) :
    w 0 = w 1 := by
  have h := hw.apply_automorphism hu
    (layeredStarSwap φ e₀U e₁U e₂U e₀C e₁C e₂C v) 0
  change w (Equiv.swap (0 : Fin 3) (1 : Fin 3) 0) = w 0 at h
  rw [Equiv.swap_apply_left] at h
  exact h.symm

/-- The two scalar equations left after identifying the upper rooms. -/
def LayeredStarReducedFixed (φ : ℝ → ℝ)
    (e₀U e₁U e₂U e₀C e₁C e₂C v u c : ℝ) : Prop :=
  selfRoomMap φ e₀C e₁C e₂C v c = c ∧
    selfRoomMap φ e₀U e₁U e₂U c u = u

/-- A symmetric layered-star solution is exactly a solution of the two reduced equations. -/
theorem layeredStarSystem_isSolution_symmetric_iff (φ : ℝ → ℝ)
    (e₀U e₁U e₂U e₀C e₁C e₂C v u c : ℝ) :
    (layeredStarSystem φ e₀U e₁U e₂U e₀C e₁C e₂C v).IsSolution
        (fun i => if i = 2 then c else u) ↔
      LayeredStarReducedFixed φ e₀U e₁U e₂U e₀C e₁C e₂C v u c := by
  constructor
  · intro hw
    constructor
    · simpa [RoomSystem.outside, layeredStarSystem, rankedStarGraph,
        SafeAgents.OpenHier.BranchingRankedRooms.starNext,
        LayeredStarReducedFixed] using hw 2
    · simpa [RoomSystem.outside, layeredStarSystem, rankedStarGraph,
        SafeAgents.OpenHier.BranchingRankedRooms.starNext,
        LayeredStarReducedFixed] using hw 0
  · intro h i
    fin_cases i
    · exact h.2
    · exact h.2
    · exact h.1

/-- The affine slope of a room whose two staying discounts agree. -/
noncomputable def layeredStarSlope (e₀ e₁ : ℝ) : ℝ := e₀ / (2 - e₁)

private theorem scalar_selfRoomMap_affine (φ : ℝ → ℝ) (e₀ e₁ outside w : ℝ) :
    selfRoomMap φ e₀ e₁ e₁ outside w =
      1 + layeredStarSlope e₀ e₁ * (outside - 1) := by
  simpa [layeredStarSlope] using
    (roomMapAffine_of_staying_eq (ι := Unit) φ (fun _ => e₀) (fun _ => e₁)
      (fun _ => e₁) (fun _ => rfl) () outside w)

/-- The explicit affine value on a layered star, parameterized by its two slopes. -/
noncomputable def layeredStarAffineValue (aU aC v : ℝ) : Fin 3 → ℝ :=
  fun i => if i = 2 then 1 + aC * (v - 1) else 1 + aU * aC * (v - 1)

/-- The two-slope value solves the layered star when staying discounts agree. -/
theorem layeredStarAffineValue_isSolution (φ : ℝ → ℝ)
    (e₀U e₁U e₀C e₁C v : ℝ) :
    (layeredStarSystem φ e₀U e₁U e₁U e₀C e₁C e₁C v).IsSolution
      (layeredStarAffineValue (layeredStarSlope e₀U e₁U)
        (layeredStarSlope e₀C e₁C) v) := by
  intro i
  fin_cases i <;>
    simp [RoomSystem.outside, layeredStarSystem, rankedStarGraph,
      SafeAgents.OpenHier.BranchingRankedRooms.starNext, layeredStarAffineValue,
      scalar_selfRoomMap_affine] <;> ring

/-- Every solution of the equal-staying-discount layered star is the explicit value. -/
theorem eq_layeredStarAffineValue_of_isSolution {φ : ℝ → ℝ}
    {e₀U e₁U e₀C e₁C v : ℝ} {w : Fin 3 → ℝ}
    (hw : (layeredStarSystem φ e₀U e₁U e₁U e₀C e₁C e₁C v).IsSolution w) :
    w = layeredStarAffineValue (layeredStarSlope e₀U e₁U)
      (layeredStarSlope e₀C e₁C) v := by
  have hC := hw 2
  have h0 := hw 0
  have h1 := hw 1
  simp [RoomSystem.outside, layeredStarSystem, rankedStarGraph,
    SafeAgents.OpenHier.BranchingRankedRooms.starNext,
    scalar_selfRoomMap_affine] at hC h0 h1
  funext i
  fin_cases i
  · change w 0 = 1 + layeredStarSlope e₀U e₁U * layeredStarSlope e₀C e₁C * (v - 1)
    rw [← h0, ← hC]
    ring
  · change w 1 = 1 + layeredStarSlope e₀U e₁U * layeredStarSlope e₀C e₁C * (v - 1)
    rw [← h1, ← hC]
    ring
  · change w 2 = 1 + layeredStarSlope e₀C e₁C * (v - 1)
    exact hC.symm

/-- Equal staying discounts in each layer make the layered-star solution unique. -/
theorem layeredStarSystem_uniqueSolution (φ : ℝ → ℝ)
    (e₀U e₁U e₀C e₁C v : ℝ) :
    (layeredStarSystem φ e₀U e₁U e₁U e₀C e₁C e₁C v).UniqueSolution := by
  intro w₁ w₂ hw₁ hw₂
  rw [eq_layeredStarAffineValue_of_isSolution hw₁,
    eq_layeredStarAffineValue_of_isSolution hw₂]

/-- In the affine layered star, the two upper values agree by symmetry reduction. -/
theorem layeredStarAffine_isSolution_leaf_eq {φ : ℝ → ℝ}
    {e₀U e₁U e₀C e₁C v : ℝ} {w : Fin 3 → ℝ}
    (hw : (layeredStarSystem φ e₀U e₁U e₁U e₀C e₁C e₁C v).IsSolution w) :
    w 0 = w 1 := by
  exact layeredStar_isSolution_leaf_eq hw
    (layeredStarSystem_uniqueSolution φ e₀U e₁U e₀C e₁C v)

/-- A concrete layered example: slopes `1/3` and `5/12`, with edge value two. -/
theorem layeredStarAffineValue_example :
    layeredStarAffineValue (layeredStarSlope (1 / 2) (1 / 2))
        (layeredStarSlope (1 / 2) (4 / 5)) 2 =
      (fun i => if i = 2 then (17 / 12 : ℝ) else (41 / 36 : ℝ)) := by
  funext i
  fin_cases i <;> norm_num [layeredStarAffineValue, layeredStarSlope]

end SafeAgents.OpenHier.BranchingSymmetryReduction

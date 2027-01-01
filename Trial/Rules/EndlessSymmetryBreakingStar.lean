import Trial.Rules.EndlessBranchingSymmetryReduction
import Trial.Rules.EndlessBranchingOptionCoupling

/-!
# Spontaneous symmetry breaking on a layered three-room star

The two upper rooms have the nonlinear level-reading map with the two explicit
fixed points `fixedA` and `fixedB`.  The center has a separate affine map and is
fixed at value `2`; its terminal edge value is `3`.  Swapping the upper rooms is
an automorphism, but the solution with upper values `(fixedA, fixedB)` is not
invariant: its transport has upper values `(fixedB, fixedA)`.
-/

namespace SafeAgents.OpenHier.M8BreakingStar

open Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingSymmetry
open SafeAgents.OpenHier.BranchingSymmetryReduction
open SafeAgents.OpenHier.ChainNonunique

/-- The layered star used for the symmetry-breaking example.  All six discounts
lie strictly between zero and one. -/
noncomputable def breakingSystem : RoomSystem (Fin 3) :=
  layeredStarSystem twoFixedΦ (1 / 2) (4 / 5) (2 / 5)
    (3 / 4) (1 / 2) (1 / 2) 3

/-- Upper values `x`, `y`, and center value `2`. -/
def breakingValue (x y : ℝ) : Fin 3 → ℝ :=
  fun i => if i = 2 then 2 else if i = 0 then x else y

/-- The center equation, independent of the level-reading law because its two
staying discounts agree. -/
theorem breakingCenter_fixed :
    selfRoomMap twoFixedΦ (3 / 4) (1 / 2) (1 / 2) 3 2 = 2 := by
  unfold selfRoomMap roomValueMap
  rw [show levelDiscount twoFixedΦ (1 / 2) (1 / 2) 2 = 1 / 2 by
    unfold levelDiscount mixedDiscount
    ring]
  norm_num

/-- Any two upper fixed points at outside value `2` give a solution of the whole
layered star. -/
theorem breakingSystem_isSolution_value {x y : ℝ}
    (hx : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 x = x)
    (hy : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 y = y) :
    breakingSystem.IsSolution (breakingValue x y) := by
  intro i
  fin_cases i
  · simpa [breakingValue, RoomSystem.outside, breakingSystem, layeredStarSystem,
      rankedStarGraph, SafeAgents.OpenHier.BranchingRankedRooms.starNext] using hx
  · simpa [breakingValue, RoomSystem.outside, breakingSystem, layeredStarSystem,
      rankedStarGraph, SafeAgents.OpenHier.BranchingRankedRooms.starNext] using hy
  · simpa [breakingValue, RoomSystem.outside, breakingSystem, layeredStarSystem,
      rankedStarGraph, SafeAgents.OpenHier.BranchingRankedRooms.starNext] using
      breakingCenter_fixed

/-- The automorphism exchanging the two upper rooms. -/
noncomputable def breakingSwap : RoomSystemIso breakingSystem breakingSystem :=
  layeredStarSwap twoFixedΦ (1 / 2) (4 / 5) (2 / 5)
    (3 / 4) (1 / 2) (1 / 2) 3

/-- The first explicit solution has distinct upper values. -/
theorem breakingValueAB_isSolution :
    breakingSystem.IsSolution (breakingValue fixedA fixedB) :=
  breakingSystem_isSolution_value selfRoomMap_twoFixedΦ_fixedA
    selfRoomMap_twoFixedΦ_fixedB

/-- The solution obtained by transporting the first one along the upper-room swap. -/
theorem breakingValueAB_transport_isSolution :
    breakingSystem.IsSolution
      (breakingValue fixedA fixedB ∘ breakingSwap.toEquiv) :=
  breakingSwap.isSolution_comp breakingValueAB_isSolution

/-- The transported solution is exactly the solution with the upper values reversed. -/
theorem breakingValueAB_transport_eq :
    breakingValue fixedA fixedB ∘ breakingSwap.toEquiv =
      breakingValue fixedB fixedA := by
  funext i
  fin_cases i <;>
    simp [breakingValue, breakingSwap, layeredStarSwap, Function.comp_apply,
      Equiv.swap_apply_def]

/-- The second explicit solution, with upper values reversed. -/
theorem breakingValueBA_isSolution :
    breakingSystem.IsSolution (breakingValue fixedB fixedA) := by
  rw [← breakingValueAB_transport_eq]
  exact breakingValueAB_transport_isSolution

/-- The first solution is not invariant under the star automorphism. -/
theorem breakingValueAB_not_invariant :
    breakingValue fixedA fixedB (breakingSwap.toEquiv 0) ≠
      breakingValue fixedA fixedB 0 := by
  change breakingValue fixedA fixedB (Equiv.swap 0 1 0) ≠
    breakingValue fixedA fixedB 0
  rw [Equiv.swap_apply_left]
  simpa [breakingValue] using (Ne.symm fixedA_ne_fixedB)

/-- A solution and its transport are distinct. -/
theorem breakingValueAB_transport_ne :
    (breakingValue fixedA fixedB ∘ breakingSwap.toEquiv) ≠
      breakingValue fixedA fixedB := by
  intro h
  apply breakingValueAB_not_invariant
  have h0 := congrFun h 0
  simpa only [Function.comp_apply] using h0

/-- The symmetric layered star does not have a unique solution. -/
theorem breakingSystem_not_unique : ¬ breakingSystem.UniqueSolution := by
  intro hu
  apply breakingValueAB_transport_ne
  exact hu breakingValueAB_transport_isSolution breakingValueAB_isSolution

/-- **Spontaneous symmetry breaking.**  The reading law is continuous and
probability-valued, the star has a nontrivial automorphism, and there are two
solutions exchanged by that automorphism although the first solution is not
invariant. -/
theorem breakingSystem_spontaneous_symmetry_breaking :
    Continuous twoFixedΦ ∧ (∀ x, twoFixedΦ x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ w w' : Fin 3 → ℝ,
        breakingSystem.IsSolution w ∧ breakingSystem.IsSolution w' ∧
        w' = w ∘ breakingSwap.toEquiv ∧ w ≠ w' ∧
        w (breakingSwap.toEquiv 0) ≠ w 0 := by
  refine ⟨continuous_twoFixedΦ, twoFixedΦ_mem_Icc,
    breakingValue fixedA fixedB,
      breakingValue fixedA fixedB ∘ breakingSwap.toEquiv,
      breakingValueAB_isSolution, breakingValueAB_transport_isSolution,
      rfl, ?_, breakingValueAB_not_invariant⟩
  exact Ne.symm breakingValueAB_transport_ne

/-! ### Positive-duration coupled solutions -/

/-- The positive duration realizing a discount in `(0,1)` at unit rate. -/
noncomputable def discountDuration (e : ℝ) : ℝ := -Real.log e

theorem expFactor_discountDuration {e : ℝ} (he : 0 < e) :
    SafeAgents.expFactor 1 (discountDuration e) = e := by
  simpa [discountDuration] using expFactor_one_neg_log he

theorem discountDuration_pos {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1) :
    0 < discountDuration e := by
  simpa [discountDuration] using neg_log_pos_of_lt_one he₀ he₁

/-- The same ranked star, viewed in the option-room coupling API. -/
def breakingOptionGraph : SafeAgents.OpenHier.BranchingOptionCoupling.RoomGraph (Fin 3) where
  next := SafeAgents.OpenHier.BranchingRankedRooms.starNext

/-- Leaving durations: `3/4` discount at the center and `1/2` upstairs. -/
noncomputable def breakingD₀ (i : Fin 3) : ℝ :=
  discountDuration (if i = 2 then 3 / 4 else 1 / 2)

/-- First staying durations: `1/2` discount at the center and `4/5` upstairs. -/
noncomputable def breakingD₁ (i : Fin 3) : ℝ :=
  discountDuration (if i = 2 then 1 / 2 else 4 / 5)

/-- Second staying durations: `1/2` discount at the center and `2/5` upstairs. -/
noncomputable def breakingD₂ (i : Fin 3) : ℝ :=
  discountDuration (if i = 2 then 1 / 2 else 2 / 5)

theorem breakingD₀_pos (i : Fin 3) : 0 < breakingD₀ i := by
  unfold breakingD₀
  split_ifs <;> apply discountDuration_pos <;> norm_num

theorem breakingD₁_pos (i : Fin 3) : 0 < breakingD₁ i := by
  unfold breakingD₁
  split_ifs <;> apply discountDuration_pos <;> norm_num

theorem breakingD₂_pos (i : Fin 3) : 0 < breakingD₂ i := by
  unfold breakingD₂
  split_ifs <;> apply discountDuration_pos <;> norm_num

@[simp] theorem expFactor_breakingD₀ (i : Fin 3) :
    SafeAgents.expFactor 1 (breakingD₀ i) = if i = 2 then 3 / 4 else 1 / 2 := by
  unfold breakingD₀
  split_ifs <;> apply expFactor_discountDuration <;> norm_num

@[simp] theorem expFactor_breakingD₁ (i : Fin 3) :
    SafeAgents.expFactor 1 (breakingD₁ i) = if i = 2 then 1 / 2 else 4 / 5 := by
  unfold breakingD₁
  split_ifs <;> apply expFactor_discountDuration <;> norm_num

@[simp] theorem expFactor_breakingD₂ (i : Fin 3) :
    SafeAgents.expFactor 1 (breakingD₂ i) = if i = 2 then 1 / 2 else 2 / 5 := by
  unfold breakingD₂
  split_ifs <;> apply expFactor_discountDuration <;> norm_num

/-- The duration fixed-point predicate is exactly the scalar symmetry system. -/
theorem breakingDurationFixedPoints_iff (w : Fin 3 → ℝ) :
    SafeAgents.OpenHier.BranchingOptionCoupling.DurationFixedPoints
      breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3 w ↔
    breakingSystem.IsSolution w := by
  constructor
  · intro h i
    have hi := h i
    dsimp only at hi ⊢
    rw [expFactor_breakingD₀, expFactor_breakingD₁, expFactor_breakingD₂] at hi
    unfold breakingSystem layeredStarSystem rankedStarGraph RoomSystem.outside
    unfold SafeAgents.OpenHier.BranchingOptionCoupling.outside breakingOptionGraph at hi
    exact hi
  · intro h i
    have hi := h i
    dsimp only at hi ⊢
    rw [expFactor_breakingD₀, expFactor_breakingD₁, expFactor_breakingD₂]
    unfold breakingSystem layeredStarSystem rankedStarGraph RoomSystem.outside at hi
    unfold SafeAgents.OpenHier.BranchingOptionCoupling.outside breakingOptionGraph
    exact hi

/-- Positivity of an explicit upper/center value vector. -/
theorem breakingValue_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (i : Fin 3) :
    0 < breakingValue x y i := by
  fin_cases i
  · simpa [breakingValue] using hx
  · simpa [breakingValue] using hy
  · norm_num [breakingValue]

@[simp] theorem breakingValue_zero (x y : ℝ) : breakingValue x y 0 = x := by
  simp [breakingValue]

@[simp] theorem breakingValue_one (x y : ℝ) : breakingValue x y 1 = y := by
  norm_num [breakingValue]

@[simp] theorem breakingValue_two (x y : ℝ) : breakingValue x y 2 = 2 := by
  simp [breakingValue]

/-- The canonical coupled level family associated with upper values `x`, `y`. -/
noncomputable def breakingLevel (x y : ℝ) :=
  SafeAgents.OpenHier.BranchingOptionCoupling.canonicalBranchingLevel
    3 (breakingValue x y)

/-- Positive scalar fixed points lift to an actual coupled branching solution. -/
theorem moveCoupledBreakingValue {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxfixed : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 x = x)
    (hyfixed : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 y = y) :
    SafeAgents.OpenHier.BranchingOptionCoupling.MoveCoupledBranching
      breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3
      SafeAgents.OpenHier.BranchingOptionCoupling.uniformPolicy
      SafeAgents.OpenHier.BranchingOptionCoupling.unitCounts (breakingLevel x y) := by
  unfold breakingLevel
  refine SafeAgents.OpenHier.BranchingOptionCoupling.moveCoupledBranching_of_fixedPoints
    twoFixedΦ_mem_Icc (fun i => (breakingD₁_pos i).le)
      (fun i => (breakingD₂_pos i).le) (by norm_num) (breakingValue_pos hx hy) ?_
  exact (breakingDurationFixedPoints_iff _).2
    (breakingSystem_isSolution_value hxfixed hyfixed)

/-- The first asymmetric coupled solution. -/
theorem moveCoupledBreakingAB :
    SafeAgents.OpenHier.BranchingOptionCoupling.MoveCoupledBranching
      breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3
      SafeAgents.OpenHier.BranchingOptionCoupling.uniformPolicy
      SafeAgents.OpenHier.BranchingOptionCoupling.unitCounts
      (breakingLevel fixedA fixedB) :=
  moveCoupledBreakingValue fixedA_pos fixedB_pos
    selfRoomMap_twoFixedΦ_fixedA selfRoomMap_twoFixedΦ_fixedB

/-- The second asymmetric coupled solution, with the upper values exchanged. -/
theorem moveCoupledBreakingBA :
    SafeAgents.OpenHier.BranchingOptionCoupling.MoveCoupledBranching
      breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3
      SafeAgents.OpenHier.BranchingOptionCoupling.uniformPolicy
      SafeAgents.OpenHier.BranchingOptionCoupling.unitCounts
      (breakingLevel fixedB fixedA) :=
  moveCoupledBreakingValue fixedB_pos fixedA_pos
    selfRoomMap_twoFixedΦ_fixedB selfRoomMap_twoFixedΦ_fixedA

/-- Low values of a canonical coupled level family are its branching values. -/
theorem lowValues_breakingLevel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    SafeAgents.OpenHier.SelfReferential.lowValues 1 (breakingLevel x y) =
      SafeAgents.OpenHier.BranchingOptionCoupling.branchingVals 3 (breakingValue x y) := by
  unfold breakingLevel
  exact SafeAgents.OpenHier.BranchingOptionCoupling.lowValues_canonicalBranchingLevel
    (by norm_num) (breakingValue_pos hx hy)

@[simp] theorem lowValues_breakingLevel_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    SafeAgents.OpenHier.SelfReferential.lowValues 1 (breakingLevel x y)
      (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) = x := by
  calc
    _ = SafeAgents.OpenHier.BranchingOptionCoupling.branchingVals 3
        (breakingValue x y) (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) :=
      congrFun (lowValues_breakingLevel hx hy) _
    _ = breakingValue x y 0 :=
      SafeAgents.OpenHier.BranchingOptionCoupling.branchingVals_room _ _ _
    _ = x := breakingValue_zero _ _

@[simp] theorem lowValues_breakingLevel_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    SafeAgents.OpenHier.SelfReferential.lowValues 1 (breakingLevel x y)
      (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 1)) = y := by
  calc
    _ = SafeAgents.OpenHier.BranchingOptionCoupling.branchingVals 3
        (breakingValue x y) (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 1)) :=
      congrFun (lowValues_breakingLevel hx hy) _
    _ = breakingValue x y 1 :=
      SafeAgents.OpenHier.BranchingOptionCoupling.branchingVals_room _ _ _
    _ = y := breakingValue_one _ _

/-- **Coupled spontaneous symmetry breaking.**  All durations are positive, and
the same symmetric room data has two coupled solutions.  Each solution assigns
different low values to the two leaves exchanged by `breakingSwap`, and the two
solutions themselves differ at leaf `0`. -/
theorem moveCoupledBreaking_spontaneous_symmetry_breaking :
    (∀ i, 0 < breakingD₀ i) ∧ (∀ i, 0 < breakingD₁ i) ∧ (∀ i, 0 < breakingD₂ i) ∧
      ∃ L L' : SafeAgents.Sit Unit (SafeAgents.OpenHier.BranchingOptionCoupling.Room (Fin 3)) → ℝ,
        SafeAgents.OpenHier.BranchingOptionCoupling.MoveCoupledBranching
          breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3
          SafeAgents.OpenHier.BranchingOptionCoupling.uniformPolicy
          SafeAgents.OpenHier.BranchingOptionCoupling.unitCounts L ∧
        SafeAgents.OpenHier.BranchingOptionCoupling.MoveCoupledBranching
          breakingOptionGraph twoFixedΦ breakingD₁ breakingD₂ breakingD₀ 3
          SafeAgents.OpenHier.BranchingOptionCoupling.uniformPolicy
          SafeAgents.OpenHier.BranchingOptionCoupling.unitCounts L' ∧
        SafeAgents.OpenHier.SelfReferential.lowValues 1 L
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) ≠
          SafeAgents.OpenHier.SelfReferential.lowValues 1 L
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 1)) ∧
        SafeAgents.OpenHier.SelfReferential.lowValues 1 L'
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) ≠
          SafeAgents.OpenHier.SelfReferential.lowValues 1 L'
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 1)) ∧
        SafeAgents.OpenHier.SelfReferential.lowValues 1 L
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) ≠
          SafeAgents.OpenHier.SelfReferential.lowValues 1 L'
            (SafeAgents.OpenHier.BranchingOptionCoupling.sit (some 0)) := by
  refine ⟨breakingD₀_pos, breakingD₁_pos, breakingD₂_pos,
    breakingLevel fixedA fixedB, breakingLevel fixedB fixedA,
    moveCoupledBreakingAB, moveCoupledBreakingBA, ?_, ?_, ?_⟩
  · rw [lowValues_breakingLevel_zero fixedA_pos fixedB_pos,
      lowValues_breakingLevel_one fixedA_pos fixedB_pos]
    exact fixedA_ne_fixedB
  · rw [lowValues_breakingLevel_zero fixedB_pos fixedA_pos,
      lowValues_breakingLevel_one fixedB_pos fixedA_pos]
    exact Ne.symm fixedA_ne_fixedB
  · rw [lowValues_breakingLevel_zero fixedA_pos fixedB_pos,
      lowValues_breakingLevel_zero fixedB_pos fixedA_pos]
    exact fixedA_ne_fixedB

end SafeAgents.OpenHier.M8BreakingStar

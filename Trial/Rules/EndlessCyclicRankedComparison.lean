import Trial.Rules.EndlessBranchingLevelReadingKernel
import Trial.Rules.EndlessBranchingRankedRooms
import Trial.Rules.EndlessCyclicLevelReadingKernel

/-!
# Cyclic branching rooms versus ranked rooms

The general branching kernel does not require acyclicity, while
`BranchingRankedRooms.RoomGraph` carries a strictly decreasing rank.  This file
separates those two notions with an explicit symmetry-breaking example.

On `Fin 4`, the successor `i ↦ i + 2` consists of two 2-cycles.  With zero
durations, every room map returns its successor value.  Consequently the
parity-alternating positive values are fixed, although they are nonconstant.
Rotation by one commutes with the successor and transports fixed points, but
changes the alternating values.  Every fixed point is invariant under rotation
by two.  Thus rotational symmetry of the system does not force constancy without
the uniqueness hypothesis used in the ranked symmetry theorem.

The same successor cannot underlie a ranked `RoomGraph`, and no natural-number
depth can satisfy the ranked depth recursion around either 2-cycle.
-/

namespace SafeAgents.OpenHier.OpenCyclicRankedComparison

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.BranchingRankedRooms

/-! ### Two cycles and their rotation -/

/-- The successor on two disjoint 2-cycles: `0 ↔ 2` and `1 ↔ 3`. -/
def pairNext (i : Fin 4) : Fin 4 := i + 2

/-- Rotation by one, which exchanges the two cycles. -/
def rotate (i : Fin 4) : Fin 4 := i + 1

/-- Values depending only on parity; these are constant on each 2-cycle. -/
def alternatingValue (a b : ℝ) (i : Fin 4) : ℝ :=
  if i.val % 2 = 0 then a else b

theorem pairNext_pairNext (i : Fin 4) : pairNext (pairNext i) = i := by
  fin_cases i <;> rfl

theorem pairNext_ne_self (i : Fin 4) : pairNext i ≠ i := by
  fin_cases i <;> decide

theorem rotate_pairNext (i : Fin 4) :
    rotate (pairNext i) = pairNext (rotate i) := by
  fin_cases i <;> rfl

theorem rotate_rotate (i : Fin 4) : rotate (rotate i) = pairNext i := by
  fin_cases i <;> rfl

@[simp] theorem alternatingValue_pairNext (a b : ℝ) (i : Fin 4) :
    alternatingValue a b (pairNext i) = alternatingValue a b i := by
  fin_cases i <;> rfl

theorem alternatingValue_nonconstant {a b : ℝ} (hab : a ≠ b) :
    alternatingValue a b 0 ≠ alternatingValue a b 1 := by
  simpa [alternatingValue] using hab

/-! ### The ranked rank and depth obstructions -/

/-- Depth recursion for a total successor map, without assuming a rank certificate. -/
def TotalDepth {ι : Type*} (next : ι → ι) (depth : ι → ℕ) : Prop :=
  ∀ i, depth i = depth (next i) + 1

/-- A ranked room graph cannot have the two-cycle successor `pairNext`. -/
theorem pairNext_not_ranked :
    ¬ ∃ G : RoomGraph (Fin 4), ∀ i, G.next i = some (pairNext i) := by
  rintro ⟨G, hG⟩
  let i : Fin 4 := 0
  have hnext : G.next (pairNext i) = some i := by
    rw [hG, pairNext_pairNext]
  have h₁ := G.rank_next_lt i (pairNext i) (hG i)
  have h₂ := G.rank_next_lt (pairNext i) i hnext
  omega

/-- No natural-number depth satisfies the successor recursion around a 2-cycle. -/
theorem pairNext_no_totalDepth (depth : Fin 4 → ℕ) :
    ¬ TotalDepth pairNext depth := by
  intro hdepth
  let i : Fin 4 := 0
  have h₁ := hdepth i
  have h₂ := hdepth (pairNext i)
  rw [pairNext_pairNext] at h₂
  omega

/-- A ranked `RoomDepth` would restrict to a total depth on `pairNext`. -/
theorem pairNext_no_rankedDepth :
    ¬ ∃ (G : RoomGraph (Fin 4)) (depth : Fin 4 → ℕ),
      (∀ i, G.next i = some (pairNext i)) ∧ RoomDepth G depth := by
  rintro ⟨G, depth, hG, hdepth⟩
  apply pairNext_no_totalDepth depth
  intro i
  exact hdepth.next i (pairNext i) (hG i)

/-! ### Zero-duration branching data on the two cycles -/

/-- Branching data with total successor `pairNext` and all durations zero. -/
noncomputable def pairBranchData : BranchData (Fin 4) where
  next i := some (pairNext i)
  d₀ _ := 0
  d₁ _ := 0
  d₂ _ := 0

/-- The room map for `pairBranchData` simply returns the outside value. -/
theorem branchRoomMap_pairBranchData (φ : ℝ → ℝ) (i : Fin 4)
    (outside own : ℝ) :
    branchRoomMap φ pairBranchData i outside own = outside := by
  simpa [branchRoomMap, pairBranchData,
    SafeAgents.OpenHier.CyclicLevelReadingKernel.cyclicRoomMap] using
    (SafeAgents.OpenHier.CyclicLevelReadingKernel.cyclicRoomMap_zero_durations
      (n := 4) φ i outside own)

/-- Room values on the two cycles, together with a value at the unused edge state. -/
def pairStateValue (v a b : ℝ) : Option (Fin 4) → ℝ
  | none => v
  | some i => alternatingValue a b i

/-- Every choice of parity values gives a branching fixed point. -/
theorem pairStateValue_fixed (φ : ℝ → ℝ) (v a b : ℝ) :
    BranchFixedPoints φ pairBranchData v (pairStateValue v a b) := by
  refine ⟨rfl, ?_⟩
  intro i
  rw [branchRoomMap_pairBranchData]
  exact alternatingValue_pairNext a b i

/-- Positivity of the explicit state values. -/
theorem pairStateValue_pos {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    BranchPositive (pairStateValue v a b) := by
  intro x
  cases x with
  | none => exact hv
  | some i =>
      fin_cases i <;> simp [pairStateValue, alternatingValue, ha, hb]

/-- The explicit alternating values are nonconstant on rooms. -/
theorem pairStateValue_nonconstant {v a b : ℝ} (hab : a ≠ b) :
    pairStateValue v a b (some 0) ≠ pairStateValue v a b (some 1) := by
  exact alternatingValue_nonconstant hab

/-! ### Rotation transports solutions but need not preserve them -/

/-- Rotation on the branching state space, fixing the edge. -/
def rotateState : Option (Fin 4) → Option (Fin 4) := Option.map rotate

@[simp] theorem rotateState_none : rotateState none = none := rfl

@[simp] theorem rotateState_some (i : Fin 4) :
    rotateState (some i) = some (rotate i) := rfl

/-- The successor data commute with rotation. -/
theorem pairBranchData_next_rotate (i : Fin 4) :
    pairBranchData.next (rotate i) = (pairBranchData.next i).map rotate := by
  simp [pairBranchData, rotate_pairNext]

/-- Rotation by one is an automorphism of all the scalar branching data. -/
noncomputable def pairBranchRelabel : Relabel pairBranchData pairBranchData where
  equiv := finRotate 4
  next_eq := by
    intro i
    fin_cases i <;> rfl
  d₀_eq := by intro i; rfl
  d₁_eq := by intro i; rfl
  d₂_eq := by intro i; rfl

@[simp] theorem pairBranchRelabel_apply (i : Fin 4) :
    pairBranchRelabel.equiv i = rotate i := by
  fin_cases i <;> rfl

/-- Rotation pulls back every fixed point to another fixed point. -/
theorem pairBranchFixed_comp_rotate {φ : ℝ → ℝ} {v : ℝ} {w : Option (Fin 4) → ℝ}
    (hw : BranchFixedPoints φ pairBranchData v w) :
    BranchFixedPoints φ pairBranchData v (w ∘ rotateState) := by
  refine ⟨?_, ?_⟩
  · exact hw.1
  · intro i
    rw [branchRoomMap_pairBranchData]
    have hi := hw.2 (rotate i)
    rw [branchRoomMap_pairBranchData] at hi
    rw [pairBranchData_next_rotate] at hi
    exact hi

/-- Rotating an explicit fixed point again gives an explicit fixed point. -/
theorem pairStateValue_rotate_fixed (φ : ℝ → ℝ) (v a b : ℝ) :
    BranchFixedPoints φ pairBranchData v (pairStateValue v a b ∘ rotateState) :=
  pairBranchFixed_comp_rotate (pairStateValue_fixed φ v a b)

/-- Pulling back the explicit values by rotation swaps the two parity values. -/
theorem pairStateValue_comp_rotate (v a b : ℝ) :
    pairStateValue v a b ∘ rotateState = pairStateValue v b a := by
  funext x
  cases x with
  | none => rfl
  | some i =>
      fin_cases i <;> rfl

/-- Rotation changes every nonconstant alternating fixed point. -/
theorem pairStateValue_rotate_ne {v a b : ℝ} (hab : a ≠ b) :
    pairStateValue v a b ∘ rotateState ≠ pairStateValue v a b := by
  rw [pairStateValue_comp_rotate]
  intro h
  have h₀ : b = a := by
    simpa [pairStateValue, alternatingValue] using congrFun h (some 0)
  exact hab h₀.symm

/-- Every fixed point is invariant under the half-turn `rotate ∘ rotate`. -/
theorem pairBranchFixed_rotate_rotate {φ : ℝ → ℝ} {v : ℝ} {w : Option (Fin 4) → ℝ}
    (hw : BranchFixedPoints φ pairBranchData v w) (i : Fin 4) :
    w (some (rotate (rotate i))) = w (some i) := by
  have hi := hw.2 i
  rw [branchRoomMap_pairBranchData] at hi
  simpa [pairBranchData, rotate_rotate] using hi

/-! ### Positive non-uniqueness, including coupled solutions -/

/-- Two distinct positive fixed points, both nonconstant on the rooms. -/
theorem pairBranchFixedPoints_positive_nonunique (φ : ℝ → ℝ) :
    ∃ w w' : Option (Fin 4) → ℝ,
      BranchPositive w ∧ BranchPositive w' ∧
      BranchFixedPoints φ pairBranchData 2 w ∧
      BranchFixedPoints φ pairBranchData 2 w' ∧
      w ≠ w' ∧
      (∃ i j, w (some i) ≠ w (some j)) ∧
      (∃ i j, w' (some i) ≠ w' (some j)) := by
  refine ⟨pairStateValue 2 1 2, pairStateValue 2 2 1, ?_, ?_,
    pairStateValue_fixed φ 2 1 2, pairStateValue_fixed φ 2 2 1, ?_, ?_, ?_⟩
  · exact pairStateValue_pos (by norm_num) (by norm_num) (by norm_num)
  · exact pairStateValue_pos (by norm_num) (by norm_num) (by norm_num)
  · intro h
    have h₀ := congrFun h (some 0)
    norm_num [pairStateValue, alternatingValue] at h₀
  · exact ⟨0, 1, pairStateValue_nonconstant (by norm_num : (1 : ℝ) ≠ 2)⟩
  · exact ⟨0, 1, pairStateValue_nonconstant (by norm_num : (2 : ℝ) ≠ 1)⟩

/-- Canonical levels determine positive state values. -/
theorem canonicalBranchLevel_injective_of_positive {w w' : Option (Fin 4) → ℝ}
    (hw : BranchPositive w) (hw' : BranchPositive w')
    (h : canonicalBranchLevel w = canonicalBranchLevel w') : w = w' := by
  have hlow := congrArg branchLowVals h
  rwa [branchLowVals_canonicalBranchLevel hw,
    branchLowVals_canonicalBranchLevel hw'] at hlow

/-- The cyclic system has two distinct positive canonical coupled solutions.
Only the staying durations need to be nonnegative in the coupling theorem; here
all three durations are zero. -/
theorem pairMoveCoupledBranch_positive_nonunique {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∃ w w' : Option (Fin 4) → ℝ,
      BranchPositive w ∧ BranchPositive w' ∧
      BranchFixedPoints φ pairBranchData 2 w ∧
      BranchFixedPoints φ pairBranchData 2 w' ∧
      MoveCoupledBranch φ pairBranchData 2 uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w) ∧
      MoveCoupledBranch φ pairBranchData 2 uniformPolicyBranch unitCountsBranch
        (canonicalBranchLevel w') ∧
      canonicalBranchLevel w ≠ canonicalBranchLevel w' := by
  obtain ⟨w, w', hw, hw', hfix, hfix', hne, _, _⟩ :=
    pairBranchFixedPoints_positive_nonunique φ
  have hd : ∀ i : Fin 4, 0 ≤ pairBranchData.d₁ i ∧ 0 ≤ pairBranchData.d₂ i := by
    intro i
    norm_num [pairBranchData]
  refine ⟨w, w', hw, hw', hfix, hfix', ?_, ?_, ?_⟩
  · exact moveCoupledBranch_of_fixedPoints hφ (fun i => (hd i).1) (fun i => (hd i).2)
      hw hfix
  · exact moveCoupledBranch_of_fixedPoints hφ (fun i => (hd i).1) (fun i => (hd i).2)
      hw' hfix'
  · intro h
    exact hne (canonicalBranchLevel_injective_of_positive hw hw' h)

end SafeAgents.OpenHier.OpenCyclicRankedComparison

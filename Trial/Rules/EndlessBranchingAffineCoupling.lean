import Trial.Rules.EndlessBranchingOptionCoupling
import Trial.Rules.EndlessBranchingDynamics
import Trial.Rules.EndlessBranchingSymmetry
import Mathlib

/-!
# Coupled uniqueness on ranked branching graphs

The scalar branching development already has an explicit affine fixed point and a
uniqueness proof.  This file transfers scalar uniqueness back to the actual
`MoveCoupledBranching` solutions, including the common edge, and specializes the
transfer to equal staying durations on an arbitrary ranked finite graph.
-/

namespace SafeAgents.OpenHier.BranchingAffineCoupling

open Set Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingOptionCoupling
open SafeAgents.WholeLow

variable {ι : Type} [Fintype ι] {g : RoomGraph ι} {φ : ℝ → ℝ}
  {d₁ d₂ d₀ : ι → ℝ} {v : ℝ}

/-- Every coupled branching solution has unit goal count at every room and at the edge. -/
theorem moveCoupledBranching_counts_eq_one
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L)
    {s : Sit Unit (Room ι)} (hs : s ∈ places ι) : V () s = 1 := by
  unfold MoveCoupledBranching branchingLevelData at hc
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  cases x with
  | none =>
      have h := hc.counts.edge () (sit none) (sit_mem none)
        (branching_no_hand (sit_mem none)) branching_edge_none
      simpa [branchingData] using h
  | some i => exact branching_counts_room hc i

/-- Positive scalar uniqueness identifies the room low values of two coupled solutions. -/
theorem moveCoupledBranching_unique_values_of_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hunique : ∀ {w w' : ι → ℝ}, (∀ i, 0 < w i) → (∀ i, 0 < w' i) →
      DurationFixedPoints g φ d₁ d₂ d₀ v w →
      DurationFixedPoints g φ d₁ d₂ d₀ v w' → w = w')
    {p p' : Sit Unit (Room ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room ι) → ℝ} {L L' : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledBranching g φ d₁ d₂ d₀ v p' V' L') :
    roomLowVals L = roomLowVals L' := by
  obtain ⟨hw, hfixed⟩ := moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc
  obtain ⟨hw', hfixed'⟩ := moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc'
  exact hunique hw hw' hfixed hfixed'

/-- Scalar uniqueness gives uniqueness of all coupled levels and counts on `places`,
and of the policy at every room.  The edge level is included through its prescribed
low value `v`. -/
theorem moveCoupledBranching_unique_on_places_of_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hunique : ∀ {w w' : ι → ℝ}, (∀ i, 0 < w i) → (∀ i, 0 < w' i) →
      DurationFixedPoints g φ d₁ d₂ d₀ v w →
      DurationFixedPoints g φ d₁ d₂ d₀ v w' → w = w')
    {p p' : Sit Unit (Room ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room ι) → ℝ} {L L' : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledBranching g φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places ι, L s = L' s) ∧
      (∀ s ∈ places ι, V () s = V' () s) ∧
      (∀ i : ι, ∀ a, p (sit (some i)) a = p' (sit (some i)) a) := by
  have hlow := moveCoupledBranching_unique_values_of_scalar_unique
    hφ hd₁ hd₂ hunique hc hc'
  have hroom (i : ι) : L (sit (some i)) = L' (sit (some i)) := by
    apply lowOf_inj one_ne_zero
    exact congrFun hlow i
  have hedgeLow : lowValues 1 L (sit (none : Option ι)) =
      lowValues 1 L' (sit (none : Option ι)) :=
    (moveCoupledBranching_lowValues_edge hc).trans
      (moveCoupledBranching_lowValues_edge hc').symm
  have hedge : L (sit (none : Option ι)) = L' (sit (none : Option ι)) := by
    apply lowOf_inj one_ne_zero
    exact hedgeLow
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
    cases x with
    | none => exact hedge
    | some i => exact hroom i
  · intro s hs
    rw [moveCoupledBranching_counts_eq_one hc hs,
      moveCoupledBranching_counts_eq_one hc' hs]
  · intro i a
    exact (moveCoupledBranching_policy_room hc i a).trans
      (moveCoupledBranching_policy_room hc' i a).symm

/-- Every coupled solution has the canonical levels associated with its own positive
scalar fixed point whenever that scalar fixed point is unique. -/
theorem moveCoupledBranching_eq_canonical_of_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v)
    (hunique : ∀ {w w' : ι → ℝ}, (∀ i, 0 < w i) → (∀ i, 0 < w' i) →
      DurationFixedPoints g φ d₁ d₂ d₀ v w →
      DurationFixedPoints g φ d₁ d₂ d₀ v w' → w = w')
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    ∀ s ∈ places ι, L s = canonicalBranchingLevel v (roomLowVals L) s := by
  obtain ⟨hw, hfixed⟩ := moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc
  have hc_can : MoveCoupledBranching g φ d₁ d₂ d₀ v uniformPolicy unitCounts
      (canonicalBranchingLevel v (roomLowVals L)) :=
    moveCoupledBranching_of_fixedPoints hφ hd₁ hd₂ hv hw hfixed
  exact (moveCoupledBranching_unique_on_places_of_scalar_unique
    hφ hd₁ hd₂ hunique hc hc_can).1

/-- Add a rank certificate to the graph used by the concrete coupled model. -/
def toBranchRoomGraph {ι : Type} (g : RoomGraph ι) (rank : ι → ℕ)
    (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i) :
    SafeAgents.OpenHier.BranchingDynamics.BranchRoomGraph ι where
  next := g.next
  rank := rank
  rank_lt := hrank

omit [Fintype ι] in
/-- The duration scalar system is the affine-dynamics fixed-point system on the
same ranked graph. -/
theorem durationFixedPoints_iff_branchRoomFixed
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (w : ι → ℝ) :
    DurationFixedPoints g φ d₁ d₂ d₀ v w ↔
      SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed
        (toBranchRoomGraph g rank hrank) φ (fun i => expFactor 1 (d₀ i))
        (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) v w := by
  rw [SafeAgents.OpenHier.BranchingDynamics.branchRoomFixed_iff]
  rfl

omit [Fintype ι] in
/-- Equal staying durations make every room map affine, so ranked scalar fixed
points are unique, independently of the level-reading law `φ`. -/
theorem durationFixedPoints_unique_of_staying_eq
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (hstay : ∀ i, d₁ i = d₂ i) {w w' : ι → ℝ}
    (hw : DurationFixedPoints g φ d₁ d₂ d₀ v w)
    (hw' : DurationFixedPoints g φ d₁ d₂ d₀ v w') : w = w' := by
  have hAff : SafeAgents.OpenHier.BranchingDynamics.RoomMapAffine φ
      (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
      (fun i => expFactor 1 (d₂ i))
      (fun i => expFactor 1 (d₀ i) / (2 - expFactor 1 (d₁ i))) :=
    SafeAgents.OpenHier.BranchingDynamics.roomMapAffine_of_staying_eq
      φ _ _ _ (fun i => by rw [hstay i])
  have hwG : SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed
      (toBranchRoomGraph g rank hrank) φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) v w :=
    (durationFixedPoints_iff_branchRoomFixed rank hrank w).1 hw
  have hwG' : SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed
      (toBranchRoomGraph g rank hrank) φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) v w' :=
    (durationFixedPoints_iff_branchRoomFixed rank hrank w').1 hw'
  exact SafeAgents.OpenHier.BranchingDynamics.branchValue_unique_of_affine
    (toBranchRoomGraph g rank hrank) hAff hwG hwG'

/-- The explicit path-product value for equal staying durations. -/
noncomputable def affineBranchValue {ι : Type} (g : RoomGraph ι)
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (d₀ d₁ : ι → ℝ) (v : ℝ) : ι → ℝ :=
  SafeAgents.OpenHier.BranchingDynamics.branchValue (toBranchRoomGraph g rank hrank)
    (fun i => expFactor 1 (d₀ i) / (2 - expFactor 1 (d₁ i))) v

omit [Fintype ι] in
/-- The explicit path-product value solves the duration scalar system. -/
theorem durationFixedPoints_affineBranchValue
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (hstay : ∀ i, d₁ i = d₂ i) :
    DurationFixedPoints g φ d₁ d₂ d₀ v (affineBranchValue g rank hrank d₀ d₁ v) := by
  rw [durationFixedPoints_iff_branchRoomFixed rank hrank]
  exact SafeAgents.OpenHier.BranchingDynamics.branchValue_isFixed_of_affine
    (toBranchRoomGraph g rank hrank)
    (SafeAgents.OpenHier.BranchingDynamics.roomMapAffine_of_staying_eq
      φ _ _ _ (fun i => by rw [hstay i]))

omit [Fintype ι] in
/-- Nonnegative durations and a positive edge value make the explicit affine
branch value positive in every room. -/
theorem affineBranchValue_pos
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hv : 0 < v)
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i) :
    ∀ i, 0 < affineBranchValue g rank hrank d₀ d₁ v i := by
  have ha0 : ∀ i, 0 ≤ expFactor 1 (d₀ i) / (2 - expFactor 1 (d₁ i)) := by
    intro i
    exact div_nonneg (SafeAgents.expFactor_pos 1 (d₀ i)).le
      (two_sub_pos (SafeAgents.expFactor_le_one (by norm_num) (hd₁ i))).le
  have ha1 : ∀ i, expFactor 1 (d₀ i) / (2 - expFactor 1 (d₁ i)) ≤ 1 := by
    intro i
    apply (div_le_one
      (two_sub_pos (SafeAgents.expFactor_le_one (by norm_num) (hd₁ i)))).2
    have h₀ : expFactor 1 (d₀ i) ≤ 1 :=
      SafeAgents.expFactor_le_one (by norm_num) (hd₀ i)
    have h₁ : expFactor 1 (d₁ i) ≤ 1 :=
      SafeAgents.expFactor_le_one (by norm_num) (hd₁ i)
    linarith
  intro i
  exact SafeAgents.OpenHier.BranchingDynamics.branchValue_pos
    (G := toBranchRoomGraph g rank hrank)
    (a := fun i => expFactor 1 (d₀ i) / (2 - expFactor 1 (d₁ i))) hv ha0 ha1 i

/-- Every coupled solution has the explicit path-product room low values when the
staying durations agree. -/
theorem roomLowVals_eq_affineBranchValue_of_staying_eq
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (hstay : ∀ i, d₁ i = d₂ i)
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    roomLowVals L = affineBranchValue g rank hrank d₀ d₁ v := by
  apply durationFixedPoints_unique_of_staying_eq rank hrank hstay
  · exact (moveCoupledBranching_fixedPoints hφ hd₁ hd₂ hc).2
  · exact durationFixedPoints_affineBranchValue rank hrank hstay

/-- Every coupled level family on `places` is the canonical level of the explicit
path-product value. -/
theorem moveCoupledBranching_eq_affineBranchValue_of_staying_eq
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hv : 0 < v) (rank : ι → ℕ)
    (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (hstay : ∀ i, d₁ i = d₂ i)
    {p : Sit Unit (Room ι) → Bool → ℝ} {V : Unit → Sit Unit (Room ι) → ℝ}
    {L : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L) :
    ∀ s ∈ places ι, L s = canonicalBranchingLevel v
      (affineBranchValue g rank hrank d₀ d₁ v) s := by
  have hunique : ∀ {w w' : ι → ℝ}, (∀ i, 0 < w i) → (∀ i, 0 < w' i) →
      DurationFixedPoints g φ d₁ d₂ d₀ v w →
      DurationFixedPoints g φ d₁ d₂ d₀ v w' → w = w' := by
    intro w w' _ _ hw hw'
    exact durationFixedPoints_unique_of_staying_eq rank hrank hstay hw hw'
  have h := moveCoupledBranching_eq_canonical_of_scalar_unique
    hφ hd₁ hd₂ hv hunique hc
  rwa [roomLowVals_eq_affineBranchValue_of_staying_eq
    hφ hd₁ hd₂ rank hrank hstay hc] at h

/-- On any ranked finite branching graph, equal staying durations give uniqueness
of the actual coupled levels, counts, and room policies, without assuming steady
uniqueness or imposing a contraction condition on `φ`. -/
theorem moveCoupledBranching_unique_on_places_of_staying_eq
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (rank : ι → ℕ) (hrank : ∀ {i j : ι}, g.next i = some j → rank j < rank i)
    (hstay : ∀ i, d₁ i = d₂ i)
    {p p' : Sit Unit (Room ι) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room ι) → ℝ} {L L' : Sit Unit (Room ι) → ℝ}
    (hc : MoveCoupledBranching g φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledBranching g φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places ι, L s = L' s) ∧
      (∀ s ∈ places ι, V () s = V' () s) ∧
      (∀ i : ι, ∀ a, p (sit (some i)) a = p' (sit (some i)) a) := by
  refine moveCoupledBranching_unique_on_places_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro w w' _ _ hw hw'
  exact durationFixedPoints_unique_of_staying_eq rank hrank hstay hw hw'

end SafeAgents.OpenHier.BranchingAffineCoupling

namespace SafeAgents.OpenHier.BranchingAffineCoupling.Symmetry

open SafeAgents.OpenHier.SelfReferentialMoveLaws

variable {ι : Type} {S : SafeAgents.OpenHier.BranchingSymmetry.RoomSystem ι}

/-- View a ranked symmetry room graph as an affine-dynamics graph. -/
def roomSystemGraph (S : SafeAgents.OpenHier.BranchingSymmetry.RoomSystem ι) :
    SafeAgents.OpenHier.BranchingDynamics.BranchRoomGraph ι where
  next := S.graph.next
  rank := S.graph.rank
  rank_lt := by
    intro i j h
    exact S.graph.rank_next i j h

/-- The symmetry wrapper and the affine-dynamics wrapper have the same solutions. -/
theorem isSolution_iff_branchRoomFixed (w : ι → ℝ) :
    S.IsSolution w ↔
      SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed (roomSystemGraph S)
        S.φ S.e₀ S.e₁ S.e₂ S.edgeValue w := by
  rw [SafeAgents.OpenHier.BranchingDynamics.branchRoomFixed_iff]
  rfl

/-- Equal staying discounts give uniqueness for every ranked room system,
without any contraction or steady-uniqueness assumption. -/
theorem uniqueSolution_of_staying_eq (hstay : ∀ i, S.e₁ i = S.e₂ i) :
    S.UniqueSolution := by
  intro w₁ w₂ hw₁ hw₂
  have hAff : SafeAgents.OpenHier.BranchingDynamics.RoomMapAffine S.φ S.e₀ S.e₁ S.e₂
      (fun i => S.e₀ i / (2 - S.e₁ i)) :=
    SafeAgents.OpenHier.BranchingDynamics.roomMapAffine_of_staying_eq
      S.φ S.e₀ S.e₁ S.e₂ hstay
  have hw₁G : SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed (roomSystemGraph S)
      S.φ S.e₀ S.e₁ S.e₂ S.edgeValue w₁ := (isSolution_iff_branchRoomFixed w₁).1 hw₁
  have hw₂G : SafeAgents.OpenHier.BranchingDynamics.BranchRoomFixed (roomSystemGraph S)
      S.φ S.e₀ S.e₁ S.e₂ S.edgeValue w₂ := (isSolution_iff_branchRoomFixed w₂).1 hw₂
  exact SafeAgents.OpenHier.BranchingDynamics.branchValue_unique_of_affine
    (roomSystemGraph S) hAff hw₁G hw₂G

/-- Consequently every automorphism preserves the solution; uniqueness need not
be supplied as a separate hypothesis. -/
theorem isSolution_apply_automorphism_of_staying_eq
    (hstay : ∀ i, S.e₁ i = S.e₂ i) {w : ι → ℝ} (hw : S.IsSolution w)
    (σ : SafeAgents.OpenHier.BranchingSymmetry.RoomSystemIso S S) (i : ι) :
    w (σ.toEquiv i) = w i :=
  SafeAgents.OpenHier.BranchingSymmetry.RoomSystem.IsSolution.apply_automorphism
    hw (uniqueSolution_of_staying_eq hstay) σ i

/-- In a homogeneous ranked affine system the unique solution is constant. -/
theorem isSolution_eq_const_of_staying_eq
    (hstay : ∀ i, S.e₁ i = S.e₂ i) {w : ι → ℝ} (hw : S.IsSolution w)
    (hhom : S.IsHomogeneous) (i₀ : ι) : w = fun _ => w i₀ :=
  SafeAgents.OpenHier.BranchingSymmetry.RoomSystem.IsSolution.eq_const_of_homogeneous
    hw (uniqueSolution_of_staying_eq hstay) hhom i₀

end SafeAgents.OpenHier.BranchingAffineCoupling.Symmetry

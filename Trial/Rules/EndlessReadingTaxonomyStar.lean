import Trial.Rules.EndlessWaypointTargetReading

/-!
# A coupled reading-mechanism separation on one three-room star

The two leaf rooms leave to a common center, and the center leaves to the edge.
With the continuous law `twoFixedΦ`, self reading has two canonical coupled
solutions, while target reading has exactly one solution on all retained places.
The same graph also gives the corresponding waypoint-reading statements by
taking the waypoint to be the room itself or its leaving target.
-/

namespace SafeAgents.OpenHier.ReadingTaxonomyStar

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.BranchingTargetReading
open SafeAgents.OpenHier.BranchingWaypointTargets
open SafeAgents.OpenHier.BranchingRankedRooms
open SafeAgents.OpenHier.ChainNonunique
open SafeAgents.OpenHier.TargetReadingChain

/-- The common three-room star, with positive durations realizing `starDiscounts`. -/
noncomputable def data : BranchData (Fin 3) where
  next := starNext
  d₀ _ := dHalf
  d₁ i := if i.val < 2 then dHalf else dFourFifths
  d₂ i := if i.val < 2 then dHalf else dTwoFifths

/-- The standard decreasing rank certificate for the same star. -/
noncomputable def rankedData : RankedBranchData (Fin 3) where
  toBranchData := data
  rank := starRank
  rank_next_lt := by
    intro i j h
    exact starRoomGraph.rank_next_lt i j h

theorem data_d₀_pos : ∀ i, 0 < data.d₀ i := by
  intro i
  exact dHalf_pos

theorem data_d₁_pos : ∀ i, 0 < data.d₁ i := by
  intro i
  fin_cases i <;> simp [data, dHalf_pos, dFourFifths_pos]

theorem data_d₂_pos : ∀ i, 0 < data.d₂ i := by
  intro i
  fin_cases i <;> simp [data, dHalf_pos, dTwoFifths_pos]

theorem data_d₀_nonneg : ∀ i, 0 ≤ data.d₀ i :=
  fun i => (data_d₀_pos i).le

theorem data_d₁_nonneg : ∀ i, 0 ≤ data.d₁ i :=
  fun i => (data_d₁_pos i).le

theorem data_d₂_nonneg : ∀ i, 0 ≤ data.d₂ i :=
  fun i => (data_d₂_pos i).le

/-- Room values extended by the prescribed terminal edge value `2`. -/
noncomputable def values (z : ℝ) : BranchRoom (Fin 3) () → ℝ :=
  targetStateValues 2 (starValue z)

@[simp] theorem values_center (z : ℝ) : values z (some 2) = z := by
  simp [values, targetStateValues, starValue]

theorem values_pos {z : ℝ} (hz : 0 < z) : BranchPositive (values z) := by
  intro x
  cases x with
  | none => norm_num [values]
  | some i => exact starValue_pos hz i

/-- The two existing scalar star solutions are fixed points of the coupled
branching kernel with the durations above. -/
theorem selfFixed {z : ℝ}
    (hz : selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 z = z) :
    BranchFixedPoints twoFixedΦ data 2 (values z) := by
  refine ⟨rfl, ?_⟩
  intro i
  have hi := roomFixed_starValue hz i
  fin_cases i <;>
    simpa [branchRoomMap, data, values, RoomFixed, outside, IsFixedPt,
      starRoomGraph, starNext, starDiscounts, starE₀, starE₁, starE₂,
      targetStateValues, expFactor_dHalf, expFactor_dFourFifths,
      expFactor_dTwoFifths] using hi

/-- The first canonical self-reading coupled solution on the star. -/
theorem selfCoupled_fixedA :
    MoveCoupledBranch twoFixedΦ data 2 uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel (values fixedA)) := by
  exact moveCoupledBranch_of_fixedPoints twoFixedΦ_mem_Icc
    data_d₁_nonneg data_d₂_nonneg (values_pos fixedA_pos)
    (selfFixed selfRoomMap_twoFixedΦ_fixedA)

/-- The second canonical self-reading coupled solution on the same star. -/
theorem selfCoupled_fixedB :
    MoveCoupledBranch twoFixedΦ data 2 uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel (values fixedB)) := by
  exact moveCoupledBranch_of_fixedPoints twoFixedΦ_mem_Icc
    data_d₁_nonneg data_d₂_nonneg (values_pos fixedB_pos)
    (selfFixed selfRoomMap_twoFixedΦ_fixedB)

/-- Self reading is not unique on this explicit coupled star. -/
theorem selfCoupled_not_unique :
    ∃ p V L p' V' L',
      MoveCoupledBranch twoFixedΦ data 2 p V L ∧
      MoveCoupledBranch twoFixedΦ data 2 p' V' L' ∧
      branchLowVals L ≠ branchLowVals L' := by
  refine ⟨uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel (values fixedA),
    uniformPolicyBranch, unitCountsBranch, canonicalBranchLevel (values fixedB),
    selfCoupled_fixedA, selfCoupled_fixedB, ?_⟩
  have hA : branchLowVals (canonicalBranchLevel (values fixedA)) = values fixedA :=
    branchLowVals_canonicalBranchLevel (values_pos fixedA_pos)
  have hB : branchLowVals (canonicalBranchLevel (values fixedB)) = values fixedB :=
    branchLowVals_canonicalBranchLevel (values_pos fixedB_pos)
  intro h
  rw [hA, hB] at h
  have hcenter : fixedA = fixedB := by
    simpa using congrFun h (some 2)
  exact fixedA_ne_fixedB hcenter

/-- The two canonical self-reading solutions also have different long-term
levels at the center room itself. -/
theorem selfCoupled_levels_ne_center :
    canonicalBranchLevel (values fixedA) (branchSit (some 2)) ≠
      canonicalBranchLevel (values fixedB) (branchSit (some 2)) := by
  intro h
  rw [canonicalBranchLevel_sit, canonicalBranchLevel_sit] at h
  have hlow := congrArg (lowOf 1) h
  rw [lowOf_levelL one_ne_zero (values_pos fixedA_pos (some 2)),
    lowOf_levelL one_ne_zero (values_pos fixedB_pos (some 2)),
    values_center, values_center] at hlow
  exact fixedA_ne_fixedB hlow

/-- Target reading exists on the same ranked star, without any contraction
or continuity assumption beyond the probability bounds on the level law. -/
theorem targetCoupled_exists :
    ∃ p V L, MoveCoupledTargetBranch twoFixedΦ data 2 p V L := by
  exact moveCoupledTargetBranch_exists_of_ranked twoFixedΦ_mem_Icc rankedData
    (by norm_num) data_d₀_nonneg data_d₁_nonneg data_d₂_nonneg

/-- Any two target-reading coupled solutions agree in levels, counts, and
room policies on every retained place. -/
theorem targetCoupled_unique_on_places
    {p p' : Sit Unit (BranchRoom (Fin 3)) → Bool → ℝ}
    {V V' : Unit → Sit Unit (BranchRoom (Fin 3)) → ℝ}
    {L L' : Sit Unit (BranchRoom (Fin 3)) → ℝ}
    (hc : MoveCoupledTargetBranch twoFixedΦ data 2 p V L)
    (hc' : MoveCoupledTargetBranch twoFixedΦ data 2 p' V' L') :
    (∀ s ∈ branchPlaces (ι := Fin 3), L s = L' s) ∧
      (∀ s ∈ branchPlaces (ι := Fin 3), V () s = V' () s) ∧
      (∀ i : Fin 3, ∀ a, p (branchSit (some i)) a = p' (branchSit (some i)) a) := by
  exact moveCoupledTargetBranch_unique_on_places_of_ranked (D := rankedData)
    twoFixedΦ_mem_Icc data_d₁_nonneg data_d₂_nonneg hc hc'

/-- At the coupled-model level, self reading is the waypoint specialization
`waypoint i = some i`. -/
theorem moveCoupledWaypointBranch_self_iff {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (hself : ∀ i, D.waypoint i = some i) :
    MoveCoupledWaypointBranch φ D v p V L ↔
      MoveCoupledBranch φ D.toBranchData v p V L := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData
    MoveCoupledBranch branchLevelData
  simp only [hself]

/-- At the coupled-model level, target reading is the waypoint specialization
`waypoint i = next i`. -/
theorem moveCoupledWaypointBranch_target_iff {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : WaypointBranchData ι} {v : ℝ}
    {p : Sit Unit (BranchRoom ι) → Bool → ℝ}
    {V : Unit → Sit Unit (BranchRoom ι) → ℝ}
    {L : Sit Unit (BranchRoom ι) → ℝ}
    (htarget : ∀ i, D.waypoint i = D.next i) :
    MoveCoupledWaypointBranch φ D v p V L ↔
      MoveCoupledTargetBranch φ D.toBranchData v p V L := by
  unfold MoveCoupledWaypointBranch waypointBranchLevelData
    MoveCoupledTargetBranch targetBranchLevelData
  simp only [htarget]

/-! ### The same separation with explicit waypoint data -/

/-- Waypoints equal to the current room recover self reading. -/
noncomputable def selfWaypoints : WaypointBranchData (Fin 3) where
  toBranchData := data
  waypoint i := some i

/-- Waypoints equal to the leaving target recover target reading. -/
noncomputable def targetWaypoints : WaypointBranchData (Fin 3) where
  toBranchData := data
  waypoint i := data.next i

/-- The self-waypoint mechanism inherits both coupled solutions. -/
theorem selfWaypointCoupled_not_unique :
    ∃ p V L p' V' L',
      MoveCoupledWaypointBranch twoFixedΦ selfWaypoints 2 p V L ∧
      MoveCoupledWaypointBranch twoFixedΦ selfWaypoints 2 p' V' L' ∧
      branchLowVals L ≠ branchLowVals L' := by
  obtain ⟨p, V, L, p', V', L', hc, hc', hne⟩ := selfCoupled_not_unique
  refine ⟨p, V, L, p', V', L', ?_, ?_, hne⟩
  · exact (moveCoupledWaypointBranch_self_iff (φ := twoFixedΦ)
      (D := selfWaypoints) (v := 2) (fun _ => rfl)).2 hc
  · exact (moveCoupledWaypointBranch_self_iff (φ := twoFixedΦ)
      (D := selfWaypoints) (v := 2) (fun _ => rfl)).2 hc'

/-- The target-waypoint mechanism has a coupled solution on the same star. -/
theorem targetWaypointCoupled_exists :
    ∃ p V L, MoveCoupledWaypointBranch twoFixedΦ targetWaypoints 2 p V L := by
  obtain ⟨p, V, L, hc⟩ := targetCoupled_exists
  refine ⟨p, V, L, ?_⟩
  exact (moveCoupledWaypointBranch_target_iff (φ := twoFixedΦ)
    (D := targetWaypoints) (v := 2) (fun _ => rfl)).2 hc

/-- The target-waypoint mechanism inherits uniqueness on all retained places. -/
theorem targetWaypointCoupled_unique_on_places
    {p p' : Sit Unit (BranchRoom (Fin 3)) → Bool → ℝ}
    {V V' : Unit → Sit Unit (BranchRoom (Fin 3)) → ℝ}
    {L L' : Sit Unit (BranchRoom (Fin 3)) → ℝ}
    (hc : MoveCoupledWaypointBranch twoFixedΦ targetWaypoints 2 p V L)
    (hc' : MoveCoupledWaypointBranch twoFixedΦ targetWaypoints 2 p' V' L') :
    (∀ s ∈ branchPlaces (ι := Fin 3), L s = L' s) ∧
      (∀ s ∈ branchPlaces (ι := Fin 3), V () s = V' () s) ∧
      (∀ i : Fin 3, ∀ a, p (branchSit (some i)) a = p' (branchSit (some i)) a) := by
  exact targetCoupled_unique_on_places (p := p) (p' := p') (V := V) (V' := V')
    (L := L) (L' := L')
    ((moveCoupledWaypointBranch_target_iff (φ := twoFixedΦ)
      (D := targetWaypoints) (v := 2) (fun _ => rfl)).1 hc)
    ((moveCoupledWaypointBranch_target_iff (φ := twoFixedΦ)
      (D := targetWaypoints) (v := 2) (fun _ => rfl)).1 hc')

end SafeAgents.OpenHier.ReadingTaxonomyStar

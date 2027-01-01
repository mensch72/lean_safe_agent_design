import Trial.Rules.EndlessWeightedBranchingBanach
import Trial.Rules.EndlessBranchingTargetReading

/-!
# Weighted target reading with terminal and missing successors

The weighted branching kernel reads the staying weight at the room itself. This
module studies the target-reading counterpart: both the leaving value and the
level used by the staying mixture are the convex outside value. A zero
successor row with terminal weight one is a missing waypoint. Deterministic
rows recover the single-successor coupled target-reading model.
-/

namespace SafeAgents.OpenHier.MissingWaypointWeightedTarget

open Set Filter Topology Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach
open SafeAgents.OpenHier.TargetReadingChain
open SafeAgents.OpenHier.BranchingLevelReadingKernel
open SafeAgents.OpenHier.BranchingTargetReading
open SafeAgents.OpenHier.BranchingRankedRooms

/-! ### The weighted target-reading update -/

/-- Target reading at the convex outside value of a weighted branching room. -/
noncomputable def weightedTargetMap {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ)
    (v : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i => selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
    (outside P r v w i) (outside P r v w i)

/-- Room-local equations for weighted target reading. -/
def WeightedTargetFixed {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ)
    (v : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, weightedTargetMap φ e₀ e₁ e₂ P r v w i = w i

theorem isFixedPt_weightedTargetMap_iff {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v : ℝ} {w : ι → ℝ} :
    IsFixedPt (weightedTargetMap φ e₀ e₁ e₂ P r v) w ↔
      WeightedTargetFixed φ e₀ e₁ e₂ P r v w := by
  constructor
  · intro h i
    exact congrFun h.eq i
  · intro h
    funext i
    exact h i

/-- The target-reading update preserves the common branching box. -/
theorem weightedTargetMap_mem_branchBox {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) :
    weightedTargetMap φ e₀ e₁ e₂ P r v w ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  have hout : outside P r v w i ∈ Icc (min 1 v) (max 1 v) :=
    outside_mem_Icc hsw hw i
  have hout_pos : 0 < outside P r v w i :=
    (lt_min zero_lt_one hv).trans_le hout.1
  have hmem := roomValueMap_mem_Icc (e₀ := e₀ i) (v := outside P r v w i)
    (e := levelDiscount φ (e₁ i) (e₂ i) (outside P r v w i)) hout_pos
    (he₀0 i) (he₀1 i)
    (levelDiscount_pos (w := outside P r v w i) hφ (he₁0 i) (he₂0 i))
    (levelDiscount_le_one (w := outside P r v w i) hφ (he₁1 i) (he₂1 i))
  unfold weightedTargetMap selfRoomMap
  exact Icc_min_one_max_subset hout hmem

/-! ### The outside-value disturbance estimate -/

/-- A convex outside value is Lipschitz in the product sup norm, with constant
given by the successor row sum. -/
theorem dist_outside_le {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (w w' : ι → ℝ) (i : ι) :
    dist (outside P r v w i) (outside P r v w' i) ≤
      (∑ j, P i j) * dist w w' := by
  rw [Real.dist_eq]
  have hsumsub : (∑ j, P i j * w j) - (∑ j, P i j * w' j) =
      ∑ j, P i j * (w j - w' j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrewrite : (∑ j, P i j * w j + r i * v) -
      (∑ j, P i j * w' j + r i * v) = ∑ j, P i j * (w j - w' j) := by
    linarith
  change |(∑ j, P i j * w j + r i * v) -
    (∑ j, P i j * w' j + r i * v)| ≤ _
  rw [hrewrite]
  calc
    |∑ j, P i j * (w j - w' j)| ≤ ∑ j, |P i j * (w j - w' j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * dist w w' := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hP i j)]
      exact mul_le_mul_of_nonneg_left
        (by
          rw [← Real.dist_eq]
          exact (dist_pi_le_iff dist_nonneg).1 le_rfl j)
        (hP i j)
    _ = (∑ j, P i j) * dist w w' := (Finset.sum_mul _ _ _).symm

/-! ### Deterministic rows and the existing coupled model -/

/-- The row concentrated on the declared successor, if there is one. -/
noncomputable def deterministicP {ι : Type} [Fintype ι]
    (D : BranchData ι) : ι → ι → ℝ := by
  classical
  exact fun i j => if D.next i = some j then 1 else 0

/-- The terminal weight is one exactly when the declared successor is absent. -/
noncomputable def deterministicR {ι : Type} [Fintype ι]
    (D : BranchData ι) : ι → ℝ := by
  classical
  exact fun i => if D.next i = none then 1 else 0

/-- Deterministic successor rows are stochastic, including absent successors. -/
theorem deterministicWeights_stochastic {ι : Type} [Fintype ι]
    (D : BranchData ι) : StochasticWeights (deterministicP D) (deterministicR D) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold deterministicP
    split <;> norm_num
  · intro i
    unfold deterministicR
    split <;> norm_num
  · intro i
    cases h : D.next i with
    | none => simp [deterministicP, deterministicR, h]
    | some j => simp [deterministicP, deterministicR, h]

/-- The outside value of a deterministic row is the successor value or the
terminal edge value when the waypoint is absent. -/
theorem outside_deterministic {ι : Type} [Fintype ι]
    (D : BranchData ι) (v : ℝ) (w : ι → ℝ) (i : ι) :
    SafeAgents.OpenHier.WeightedBranchingKernel.outside
      (deterministicP D) (deterministicR D) v w i =
      targetStateValues v w (D.next i) := by
  classical
  cases h : D.next i with
  | none => simp [SafeAgents.OpenHier.WeightedBranchingKernel.outside,
      deterministicP, deterministicR, h, targetStateValues]
  | some j => simp [SafeAgents.OpenHier.WeightedBranchingKernel.outside,
      deterministicP, deterministicR, h, targetStateValues]

/-- On deterministic rows the weighted target map is exactly the existing
single-successor target-reading map. -/
theorem weightedTargetMap_deterministic {ι : Type} [Fintype ι]
    (φ : ℝ → ℝ) (D : BranchData ι) (v : ℝ) (w : ι → ℝ) :
    weightedTargetMap φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D) (deterministicR D) v w =
    fun i => targetBranchValue φ D i (targetStateValues v w (D.next i)) := by
  classical
  funext i
  simp only [weightedTargetMap, selfRoomMap, targetBranchValue, targetRoomMap,
    outside_deterministic]

/-- Deterministic weighted target equations are exactly the existing coupled
scalar target equations, with the terminal edge adjoined. -/
theorem weightedTargetFixed_deterministic_iff {ι : Type} [Fintype ι]
    {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ} {w : ι → ℝ} :
    WeightedTargetFixed φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D) (deterministicR D) v w ↔
    TargetBranchFixedPoints φ D v (targetStateValues v w) := by
  classical
  constructor
  · intro h
    refine ⟨rfl, ?_⟩
    intro i
    have hi := h i
    have hm := congrFun (weightedTargetMap_deterministic φ D v w) i
    rw [hm] at hi
    exact hi
  · intro h i
    have hm := congrFun (weightedTargetMap_deterministic φ D v w) i
    rw [hm]
    exact h.2 i

/-! ### A terminal two-room chain with an explicit solution -/

/-- Two rooms with the usual chain successor; room `1` has no successor. -/
noncomputable def missingChainData : BranchData (Fin 2) where
  next := chainNext
  d₀ _ := dHalf
  d₁ _ := dHalf
  d₂ _ := dHalf

/-- The same chain with its standard decreasing rank certificate. -/
noncomputable def missingChainRanked : RankedBranchData (Fin 2) where
  toBranchData := missingChainData
  rank := chainRank
  rank_next_lt := by
    intro i j h
    exact (chainRoomGraph 2).rank_next_lt i j h

/-- The lower room has value `4/3`, and the upper room has value `10/9`. -/
noncomputable def missingChainValues : Fin 2 → ℝ :=
  fun i => if i.val = 0 then 10 / 9 else 4 / 3

/-- Equal staying discounts make the target level law cancel. -/
theorem levelDiscount_half (φ : ℝ → ℝ) (x : ℝ) :
    levelDiscount φ (1 / 2) (1 / 2) x = 1 / 2 := by
  unfold levelDiscount mixedDiscount
  ring

/-- The explicit target value for discount one half in all three actions. -/
theorem targetRoomMap_half (φ : ℝ → ℝ) (t v : ℝ) :
    targetRoomMap φ (1 / 2) (1 / 2) (1 / 2) t v = 1 + (v - 1) / 3 := by
  unfold targetRoomMap roomValueMap
  rw [levelDiscount_half]
  field_simp
  ring

/-- Every room of the concrete chain has the same explicit target formula. -/
theorem missingChain_targetBranchValue (φ : ℝ → ℝ) (i : Fin 2) (t : ℝ) :
    targetBranchValue φ missingChainData i t = 1 + (t - 1) / 3 := by
  unfold targetBranchValue missingChainData
  simp only [expFactor_dHalf]
  exact targetRoomMap_half φ t t

/-- The displayed values solve the terminal target-reading chain equations. -/
theorem missingChainValues_fixed (φ : ℝ → ℝ) :
    TargetBranchFixedPoints φ missingChainData 2
      (targetStateValues 2 missingChainValues) := by
  refine ⟨rfl, ?_⟩
  intro i
  rw [missingChain_targetBranchValue]
  fin_cases i <;> norm_num [missingChainData, missingChainValues, targetStateValues, chainNext]

/-- The concrete chain also solves its deterministic weighted representation. -/
theorem missingChainValues_weightedFixed (φ : ℝ → ℝ) :
    WeightedTargetFixed φ (fun i => expFactor 1 (missingChainData.d₀ i))
      (fun i => expFactor 1 (missingChainData.d₁ i))
      (fun i => expFactor 1 (missingChainData.d₂ i))
      (deterministicP missingChainData) (deterministicR missingChainData)
      2 missingChainValues :=
  (weightedTargetFixed_deterministic_iff).2 (missingChainValues_fixed φ)

/-! ### Contraction and Banach fixed points -/

/-- The per-room Lipschitz coefficient for target reading at the outside value. -/
noncomputable def weightedTargetLip {ι : Type*} [Fintype ι]
    (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (v L : ℝ) (i : ι) : ℝ :=
  e₀ i * (1 + |v - 1| * |e₁ i - e₂ i| * L) * (∑ j, P i j)

/-- Pointwise sup-norm estimate for the weighted target-reading update. -/
theorem dist_weightedTargetMap_apply_le {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, weightedTargetLip e₀ e₁ e₂ P v L i ≤ K)
    {w w' : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hw' : w' ∈ branchBox (ι := ι) v) (i : ι) :
    dist (weightedTargetMap φ e₀ e₁ e₂ P r v w i)
      (weightedTargetMap φ e₀ e₁ e₂ P r v w' i) ≤ K * dist w w' := by
  obtain ⟨hP, hr, hsum⟩ := hsw
  have hsw' : StochasticWeights P r := ⟨hP, hr, hsum⟩
  have hout : outside P r v w i ∈ Icc (min 1 v) (max 1 v) :=
    outside_mem_Icc hsw' hw i
  have hout' : outside P r v w' i ∈ Icc (min 1 v) (max 1 v) :=
    outside_mem_Icc hsw' hw' i
  have hL_i : |φ (levelL 1 (outside P r v w i)) -
      φ (levelL 1 (outside P r v w' i))| ≤
      L * |outside P r v w i - outside P r v w' i| :=
    hLall _ hout _ hout'
  have hself := abs_selfRoomMap_sub_le (φ := φ)
    (e₀ := e₀ i) (e₁ := e₁ i) (e₂ := e₂ i) (v := v)
    (outside := outside P r v w i) (outside' := outside P r v w' i)
    (own := outside P r v w i) (own' := outside P r v w' i) (L := L)
    hφ (he₀0 i).le (he₁1 i) (he₂1 i) hout hL_i
  have houtdiff : |outside P r v w i - outside P r v w' i| ≤
      (∑ j, P i j) * dist w w' := by
    have h := dist_outside_le (P := P) (r := r) (v := v) hP w w' i
    rw [Real.dist_eq] at h
    exact h
  have hC0 : 0 ≤ |v - 1| * |e₁ i - e₂ i| * L :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL0
  have hcoef : 0 ≤ e₀ i * (1 + |v - 1| * |e₁ i - e₂ i| * L) :=
    mul_nonneg (he₀0 i).le (by linarith)
  change dist (selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
      (outside P r v w i) (outside P r v w i))
    (selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
      (outside P r v w' i) (outside P r v w' i)) ≤ K * dist w w'
  rw [Real.dist_eq]
  calc
    |selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
        (outside P r v w i) (outside P r v w i) -
      selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
        (outside P r v w' i) (outside P r v w' i)| ≤
      e₀ i * (|outside P r v w i - outside P r v w' i| +
        |v - 1| * |e₁ i - e₂ i| * L *
          |outside P r v w i - outside P r v w' i|) := hself
    _ = (e₀ i * (1 + |v - 1| * |e₁ i - e₂ i| * L)) *
        |outside P r v w i - outside P r v w' i| := by ring
    _ ≤ (e₀ i * (1 + |v - 1| * |e₁ i - e₂ i| * L)) *
        ((∑ j, P i j) * dist w w') :=
      mul_le_mul_of_nonneg_left houtdiff hcoef
    _ = weightedTargetLip e₀ e₁ e₂ P v L i * dist w w' := by
      unfold weightedTargetLip
      ring
    _ ≤ K * dist w w' :=
      mul_le_mul_of_nonneg_right (hbound i) dist_nonneg

/-- Global sup-norm Lipschitz estimate for weighted target reading. -/
theorem dist_weightedTargetMap_le {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, weightedTargetLip e₀ e₁ e₂ P v L i ≤ K)
    (hK0 : 0 ≤ K) {w w' : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) (hw' : w' ∈ branchBox (ι := ι) v) :
    dist (weightedTargetMap φ e₀ e₁ e₂ P r v w)
      (weightedTargetMap φ e₀ e₁ e₂ P r v w') ≤ K * dist w w' := by
  rw [dist_pi_le_iff (mul_nonneg hK0 dist_nonneg)]
  intro i
  exact dist_weightedTargetMap_apply_le hφ he₀0 he₁1 he₂1 hsw hL0 hLall
    hbound hw hw' i

/-- A bundled contraction of weighted target reading on the invariant box. -/
structure WeightedTargetContraction {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ)
    (v K : ℝ) : Prop where
  mapsTo : Set.MapsTo (weightedTargetMap φ e₀ e₁ e₂ P r v)
    (branchBox (ι := ι) v) (branchBox (ι := ι) v)
  lipschitz : ∀ (w w' : ι → ℝ),
    w ∈ branchBox (ι := ι) v → w' ∈ branchBox (ι := ι) v →
      dist (weightedTargetMap φ e₀ e₁ e₂ P r v w)
        (weightedTargetMap φ e₀ e₁ e₂ P r v w') ≤ K * dist w w'
  nonneg : 0 ≤ K
  lt_one : K < 1

/-- The local target-Lipschitz bound supplies a contraction on the box. -/
theorem weightedTargetContraction_of_weightedTargetLip
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, weightedTargetLip e₀ e₁ e₂ P v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1) :
    WeightedTargetContraction φ e₀ e₁ e₂ P r v K where
  mapsTo := fun w hw =>
    weightedTargetMap_mem_branchBox hφ he₀0 he₀1 he₁0 he₁1 he₂0 he₂1 hsw hv hw
  lipschitz := fun w w' hw hw' =>
    dist_weightedTargetMap_le hφ he₀0 he₁1 he₂1 hsw hL0 hLall hbound hK0 hw hw'
  nonneg := hK0
  lt_one := hK1

/-- Banach existence for a weighted target-reading contraction. -/
theorem weightedTargetMap_fixedPoint_exists {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v K : ℝ} (hcont : WeightedTargetContraction φ e₀ e₁ e₂ P r v K) :
    ∃ z ∈ branchBox (ι := ι) v,
      IsFixedPt (weightedTargetMap φ e₀ e₁ e₂ P r v) z ∧
      WeightedTargetFixed φ e₀ e₁ e₂ P r v z := by
  let F := weightedTargetMap φ e₀ e₁ e₂ P r v
  let S := branchBox (ι := ι) v
  have hmaps : MapsTo F S S := hcont.mapsTo
  have hKNN : (0 : ℝ) ≤ K := hcont.nonneg
  have hcontractRestr : ContractingWith ⟨K, hKNN⟩ (hmaps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hcont.lt_one
    · intro x y
      change dist (F x.1) (F y.1) ≤ K * dist x.1 y.1
      exact hcont.lipschitz x.1 y.1 x.2 y.2
  have hcomplete : IsComplete S := (branchBox_closed (ι := ι) v).isComplete
  have hz0 : (fun _ : ι => (1 : ℝ)) ∈ S := one_mem_branchBox v
  obtain ⟨z, hzS, hzfix, _⟩ :=
    ContractingWith.exists_fixedPoint' (f := F) (K := ⟨K, hKNN⟩)
      hcomplete hmaps hcontractRestr hz0 (edist_ne_top _ _)
  refine ⟨z, by simpa [S] using hzS, ?_, ?_⟩
  · simpa [F] using hzfix
  · apply (isFixedPt_weightedTargetMap_iff).1
    simpa [F] using hzfix

/-- A weighted target-reading contraction has at most one fixed point in the box. -/
theorem weightedTargetMap_fixedPoint_unique {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v K : ℝ} (hcont : WeightedTargetContraction φ e₀ e₁ e₂ P r v K)
    {z z' : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v)
    (hz' : z' ∈ branchBox (ι := ι) v)
    (hfix : IsFixedPt (weightedTargetMap φ e₀ e₁ e₂ P r v) z)
    (hfix' : IsFixedPt (weightedTargetMap φ e₀ e₁ e₂ P r v) z') : z = z' := by
  have h := hcont.lipschitz z z' hz hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' :=
        mul_lt_mul_of_pos_right hcont.lt_one hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)

/-- Uniqueness transferred to the room-local weighted target equations. -/
theorem weightedTargetFixed_unique_in_box {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {v K : ℝ} (hcont : WeightedTargetContraction φ e₀ e₁ e₂ P r v K)
    {w w' : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hw' : w' ∈ branchBox (ι := ι) v)
    (hfix : WeightedTargetFixed φ e₀ e₁ e₂ P r v w)
    (hfix' : WeightedTargetFixed φ e₀ e₁ e₂ P r v w') : w = w' :=
  weightedTargetMap_fixedPoint_unique hcont hw hw'
    ((isFixedPt_weightedTargetMap_iff).2 hfix)
    ((isFixedPt_weightedTargetMap_iff).2 hfix')

/-! ### Coupled and ranked deterministic specializations -/

/-- For deterministic rows, canonical coupled target reading is equivalent to
the weighted target equations.  The terminal edge is adjoined by
`targetStateValues`; positivity of that edge and of every room is explicit. -/
theorem moveCoupledTargetBranch_canonical_iff_weightedTargetFixed
    {ι : Type} [Fintype ι] {φ : ℝ → ℝ} {D : BranchData ι} {v : ℝ} {w : ι → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hv : 0 < v) (hw : ∀ i, 0 < w i) :
    MoveCoupledTargetBranch φ D v uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel (targetStateValues v w)) ↔
    WeightedTargetFixed φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D) (deterministicR D) v w := by
  rw [weightedTargetFixed_deterministic_iff]
  apply moveCoupledTargetBranch_canonical_iff_fixedPoints hφ hd₁ hd₂
  intro x
  cases x with
  | none => exact hv
  | some i => exact hw i

/-- Ranked uniqueness transports from the single-successor target system to
its deterministic weighted representation. -/
theorem weightedTargetFixed_unique_of_ranked_deterministic
    {ι : Type} [Fintype ι] {φ : ℝ → ℝ} {D : RankedBranchData ι} {v : ℝ}
    {w w' : ι → ℝ}
    (hw : WeightedTargetFixed φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D.toBranchData) (deterministicR D.toBranchData) v w)
    (hw' : WeightedTargetFixed φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D.toBranchData) (deterministicR D.toBranchData) v w') :
    w = w' := by
  have hw'' : TargetBranchFixedPoints φ D.toBranchData v (targetStateValues v w) :=
    (weightedTargetFixed_deterministic_iff (φ := φ) (D := D.toBranchData)
      (v := v) (w := w)).1 hw
  have hw''' : TargetBranchFixedPoints φ D.toBranchData v (targetStateValues v w') :=
    (weightedTargetFixed_deterministic_iff (φ := φ) (D := D.toBranchData)
      (v := v) (w := w')).1 hw'
  have h := targetBranchFixedPoints_unique_of_ranked (D := D) hw'' hw'''
  funext i
  exact congrFun h (some i)

/-- Every ranked deterministic weighted target system has a solution, obtained
from the existing recursive ranked target solution. -/
theorem exists_weightedTargetFixed_of_ranked_deterministic
    {ι : Type} [Fintype ι] (φ : ℝ → ℝ) (D : RankedBranchData ι) (v : ℝ) :
    ∃ w : ι → ℝ, WeightedTargetFixed φ (fun i => expFactor 1 (D.d₀ i))
      (fun i => expFactor 1 (D.d₁ i)) (fun i => expFactor 1 (D.d₂ i))
      (deterministicP D.toBranchData) (deterministicR D.toBranchData) v w := by
  refine ⟨rankedTargetSolution φ D v, ?_⟩
  apply (weightedTargetFixed_deterministic_iff (φ := φ) (D := D.toBranchData)
    (v := v) (w := rankedTargetSolution φ D v)).2
  simpa [rankedTargetStateValues] using rankedTargetStateValues_fixed φ D v

/-- The explicit values in the terminal chain are positive. -/
theorem missingChainValues_pos (i : Fin 2) : 0 < missingChainValues i := by
  fin_cases i <;> norm_num [missingChainValues]

/-- The explicit terminal chain gives a canonical coupled target-reading
solution for every probability-valued level law. -/
theorem missingChain_coupled (φ : ℝ → ℝ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    MoveCoupledTargetBranch φ missingChainData 2 uniformPolicyBranch unitCountsBranch
      (canonicalBranchLevel (targetStateValues 2 missingChainValues)) := by
  apply moveCoupledTargetBranch_of_fixedPoints hφ
    (fun i => by simpa [missingChainData] using dHalf_pos.le)
    (fun i => by simpa [missingChainData] using dHalf_pos.le)
  · intro x
    cases x with
    | none => norm_num
    | some i => exact missingChainValues_pos i
  · exact missingChainValues_fixed φ

end SafeAgents.OpenHier.MissingWaypointWeightedTarget

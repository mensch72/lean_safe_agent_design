import Trial.Rules.EndlessWeightedBranchingBanach
import Trial.Rules.EndlessBranchingRankedRooms
import Trial.Rules.EndlessBranchingDynamics

/-!
# Deterministic specialization and extraction between ranked and weighted branching

This file bridges the ranked single-successor branching rooms of
`EndlessBranchingRankedRooms` with the weighted multi-successor kernel of
`EndlessWeightedBranching`/`EndlessWeightedBranchingBanach`.

* `diracP`/`diracR` turn a `next : ι → Option ι` into stochastic successor
  weights with all mass on the single chosen successor (or on the terminal edge).
* `detP`/`detR` are the weights induced by a ranked `RoomGraph`.
* `branchFixed_iff_roomFixed` identifies the weighted `BranchFixed` equations
  with the ranked `RoomFixed` equations.
* `branchMap_picard_det` transfers the weighted Banach/Picard theorem to ranked
  rooms under a `branchLip` bound.
* `ladder_diracBranchFixed` and `eq_branchingLadderValue_of_branchFixed_det`
  identify the ranked depth ladder as a weighted fixed point and prove its
  uniqueness under a weighted contraction.
* `exists_roomGraph_of_deterministicWeights` extracts a ranked `RoomGraph` from
  a weighted system having deterministic `0/1` weights and a decreasing rank.
-/

namespace SafeAgents.OpenHier.WeightedDeterministicBridge

open Set Function Topology Filter
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach
open SafeAgents.OpenHier.BranchingRankedRooms
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.GeneralChainLadder

/-! ### Dirac stochastic weights -/

/-- Successor weights putting all mass on `next i`, or on the terminal edge when
there is no successor. -/
noncomputable def diracP {ι : Type*} [DecidableEq ι] (next : ι → Option ι)
    (i j : ι) : ℝ :=
  match next i with
  | some k => if j = k then 1 else 0
  | none => 0

/-- Terminal weight one exactly at rooms without a successor. -/
noncomputable def diracR {ι : Type*} (next : ι → Option ι) (i : ι) : ℝ :=
  match next i with
  | some _ => 0
  | none => 1

theorem diracP_nonneg {ι : Type*} [DecidableEq ι] (next : ι → Option ι)
    (i j : ι) : 0 ≤ diracP next i j := by
  unfold diracP
  cases next i with
  | none => norm_num
  | some k => by_cases h : j = k <;> simp [h]

theorem diracR_nonneg {ι : Type*} (next : ι → Option ι) (i : ι) :
    0 ≤ diracR next i := by
  unfold diracR
  cases next i <;> norm_num

theorem sum_diracP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → Option ι) (i : ι) :
    (∑ j, diracP next i j) = if next i = none then 0 else 1 := by
  unfold diracP
  cases h : next i with
  | none => simp [h]
  | some k => simp [h]

/-- The Dirac weights are stochastic. -/
theorem stochasticWeights_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → Option ι) :
    StochasticWeights (diracP next) (diracR next) := by
  refine ⟨fun i j => diracP_nonneg next i j, fun i => diracR_nonneg next i, ?_⟩
  intro i
  rw [sum_diracP]
  unfold diracR
  cases h : next i <;> simp [h]

/-- The weighted outside value of the Dirac system is the chosen successor value
or the terminal edge value. -/
theorem outside_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → Option ι) (v : ℝ) (w : ι → ℝ) (i : ι) :
    WeightedBranchingKernel.outside (diracP next) (diracR next) v w i =
      match next i with
      | some k => w k
      | none => v := by
  unfold WeightedBranchingKernel.outside
  cases h : next i with
  | none => simp [diracP, diracR, h]
  | some k =>
      have hsum : (∑ j, diracP next i j * w j) = w k := by
        simp [diracP, h]
      rw [hsum]
      simp [diracR, h]

theorem branchMap_dirac_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → Option ι) (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ)
    (v : ℝ) (w : ι → ℝ) (i : ι) :
    branchMap φ e₀ e₁ e₂ (diracP next) (diracR next) v w i =
      selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
        (match next i with
        | some k => w k
        | none => v) (w i) := by
  unfold branchMap
  rw [outside_dirac]

/-! ### Weighted systems induced by a ranked room graph -/

/-- Successor weights induced by a ranked `RoomGraph`. -/
noncomputable def detP {ι : Type*} [DecidableEq ι] (G : RoomGraph ι) :
    ι → ι → ℝ :=
  diracP G.next

/-- Terminal weight induced by a ranked `RoomGraph`. -/
noncomputable def detR {ι : Type*} (G : RoomGraph ι) : ι → ℝ :=
  diracR G.next

theorem stochasticWeights_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) : StochasticWeights (detP G) (detR G) :=
  stochasticWeights_dirac G.next

theorem outside_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (v : ℝ) (w : ι → ℝ) (i : ι) :
    WeightedBranchingKernel.outside (detP G) (detR G) v w i =
      BranchingRankedRooms.outside G v w i := by
  rw [detP, detR, outside_dirac]
  unfold BranchingRankedRooms.outside
  cases G.next i <;> rfl

theorem branchMap_det_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ)
    (v : ℝ) (w : ι → ℝ) (i : ι) :
    branchMap φ e₀ e₁ e₂ (detP G) (detR G) v w i =
      selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
        (BranchingRankedRooms.outside G v w i) (w i) := by
  unfold branchMap
  rw [outside_det]

/-- The weighted `BranchFixed` equations of a ranked graph's Dirac weights are
exactly its `RoomFixed` equations. -/
theorem branchFixed_iff_roomFixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (D : RoomDiscounts ι) (φ : ℝ → ℝ) (v : ℝ)
    (w : ι → ℝ) :
    BranchFixed φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v w ↔
      ∀ i, RoomFixed G φ D v w i := by
  unfold BranchFixed RoomFixed IsFixedPt
  constructor
  · intro h i
    simpa only [outside_det] using h i
  · intro h i
    simpa only [outside_det] using h i

/-- Weighted contraction on a ranked graph's Dirac weights. -/
theorem weightedBranchContraction_det_of_branchLip
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) {φ : ℝ → ℝ} {D : RoomDiscounts ι}
    {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hv : 0 < v) (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip D.e₀ D.e₁ D.e₂ (detP G) v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1) :
    WeightedBranchContraction φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v K :=
  weightedBranchContraction_of_branchLip hφ D.e₀_pos D.e₀_le_one
    D.e₁_pos D.e₁_le_one D.e₂_pos D.e₂_le_one
    (stochasticWeights_det G) hv hL0 hLall hbound hK0 hK1

/-- Uniqueness of ranked room solutions in the box from the weighted
`branchLip` contraction bound. -/
theorem roomFixed_unique_of_branchLip
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) {φ : ℝ → ℝ} {D : RoomDiscounts ι}
    {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hv : 0 < v) (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip D.e₀ D.e₁ D.e₂ (detP G) v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    {w w' : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) (hw' : w' ∈ branchBox (ι := ι) v)
    (hfix : ∀ i, RoomFixed G φ D v w i)
    (hfix' : ∀ i, RoomFixed G φ D v w' i) :
    w = w' := by
  have hcont := weightedBranchContraction_det_of_branchLip G hφ hv hL0 hLall
    hbound hK0 hK1
  exact branchFixed_unique_in_box hcont hw hw'
    ((branchFixed_iff_roomFixed G D φ v w).2 hfix)
    ((branchFixed_iff_roomFixed G D φ v w').2 hfix')

/-- Ranked existence transferred from the ranked layer construction into the
weighted `BranchFixed` language. -/
theorem exists_det_branchFixed_of_ranked
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (D : RoomDiscounts ι) {v : ℝ} (hv : 0 < v) :
    ∃ w ∈ branchBox (ι := ι) v,
      BranchFixed φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v w ∧
      (∀ i, RoomFixed G φ D v w i) := by
  obtain ⟨w, _hpos, hmem, hfix⟩ := exists_roomSolution G hφc hφ D hv
  have hbox : w ∈ branchBox (ι := ι) v := (mem_branchBox).2 hmem
  exact ⟨w, hbox, (branchFixed_iff_roomFixed G D φ v w).2 hfix, hfix⟩

/-- The weighted Picard theorem specialized to deterministic ranked rooms: a
`branchLip` contraction gives a room solution in the box and convergence of
weighted Picard iteration to it. -/
theorem roomSolution_picard_of_branchLip
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) {φ : ℝ → ℝ} {D : RoomDiscounts ι}
    {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hv : 0 < v) (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip D.e₀ D.e₁ D.e₂ (detP G) v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (z0 : ι → ℝ) (hz0 : z0 ∈ branchBox (ι := ι) v) :
    ∃ z ∈ branchBox (ι := ι) v,
      (∀ i, RoomFixed G φ D v z i) ∧
      BranchFixed φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v z ∧
      Tendsto (fun n : ℕ =>
        (branchMap φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v)^[n] z0)
        atTop (𝓝 z) ∧
      (∀ n : ℕ,
        dist ((branchMap φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v)^[n] z0) z ≤
          dist z0 (branchMap φ D.e₀ D.e₁ D.e₂ (detP G) (detR G) v z0) *
            K ^ n / (1 - K)) := by
  have hcont := weightedBranchContraction_det_of_branchLip G hφ hv hL0 hLall
    hbound hK0 hK1
  obtain ⟨z, hz, _hfix, hbf, htend, ha, _hb, _huniq⟩ :=
    branchMap_picard hcont z0 hz0
  exact ⟨z, hz, (branchFixed_iff_roomFixed G D φ v z).1 hbf, hbf, htend, ha⟩

/-! ### Finite boxes, deterministic extraction, and the depth ladder -/

/-- Deterministic `0/1` successor weights: one chosen successor, or the terminal
edge. -/
def DeterministicWeights {ι : Type*} [DecidableEq ι]
    (P : ι → ι → ℝ) (r : ι → ℝ) : Prop :=
  ∃ next : ι → Option ι,
    (∀ i j, P i j = diracP next i j) ∧ (∀ i, r i = diracR next i)

/-- Every deterministic weighted system satisfying strict rank decrease on its
chosen successor is the Dirac system of a ranked `RoomGraph`. -/
theorem exists_roomGraph_of_deterministicWeights
    {ι : Type*} [DecidableEq ι]
    {P : ι → ι → ℝ} {r : ι → ℝ}
    (hdet : DeterministicWeights P r) (rank : ι → ℕ)
    (hrank : ∀ i j, P i j ≠ 0 → rank j < rank i) :
    ∃ G : RoomGraph ι, P = detP G ∧ r = detR G := by
  obtain ⟨next, hP, hr⟩ := hdet
  have hstep : ∀ i j, next i = some j → rank j < rank i := by
    intro i j hij
    apply hrank i j
    rw [hP i j]
    simp [diracP, hij]
  let G : RoomGraph ι :=
    { next := next
      rank := rank
      rank_next_lt := hstep }
  refine ⟨G, ?_, ?_⟩
  · funext i j
    simpa [G, detP] using hP i j
  · funext i
    simpa [G, detR] using hr i

/-- A terminal room in the weighted Dirac system: the outside value is the edge
value and the row has no successor mass. -/
theorem all_terminal_dirac_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : ι → Option ι) (hnone : ∀ i, next i = none)
    (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ) (v : ℝ) (w : ι → ℝ) :
    BranchFixed φ e₀ e₁ e₂ (diracP next) (diracR next) v w ↔
      ∀ i, selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) v (w i) = w i := by
  unfold BranchFixed
  constructor <;> intro h i
  · have hi := h i
    rw [outside_dirac] at hi
    simpa [hnone i] using hi
  · have hi := h i
    rw [outside_dirac]
    simpa [hnone i] using hi

/-- A constant-discount `RoomDiscounts` package. -/
def constRoomDiscounts {ι : Type*} (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    RoomDiscounts ι where
  e₀ := fun _ => δ
  e₁ := fun _ => δ
  e₂ := fun _ => δ
  e₀_pos := fun _ => h0
  e₀_le_one := fun _ => h1
  e₁_pos := fun _ => h0
  e₁_le_one := fun _ => h1
  e₂_pos := fun _ => h0
  e₂_le_one := fun _ => h1

/-- The explicit depth ladder lies in the branching box. -/
theorem branchingLadderValue_mem_Icc {ι : Type*} {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (depth : ι → ℕ) (i : ι) :
    branchingLadderValue δ v depth i ∈ Icc (min 1 v) (max 1 v) := by
  unfold branchingLadderValue
  have hs0 : 0 ≤ ladderSlope δ := (ladderSlope_pos hδ0 hδ1).le
  have hs1 : ladderSlope δ ≤ 1 := by
    unfold ladderSlope
    rw [div_le_one (two_sub_pos hδ1)]
    linarith
  have hp0 : 0 ≤ (ladderSlope δ) ^ depth i := pow_nonneg hs0 _
  have hp1 : (ladderSlope δ) ^ depth i ≤ 1 := pow_le_one₀ hs0 hs1
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, max_eq_right hv1]
    constructor
    · nlinarith [mul_nonneg hp0 (sub_nonneg.2 hv1)]
    · nlinarith [mul_le_mul_of_nonneg_right hp1 (sub_nonneg.2 hv1)]
  · rw [min_eq_right hv1, max_eq_left hv1]
    constructor
    · have hnonneg : 0 ≤ (1 - v) * (1 - (ladderSlope δ) ^ depth i) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0 (sub_nonpos.2 hv1)]

/-- The depth ladder is a fixed point of the Dirac weighted system of a ranked
graph with a common discount. -/
theorem ladder_diracBranchFixed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (depth : ι → ℕ) (hdepth : RoomDepth G depth)
    {φ : ℝ → ℝ} {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v (branchingLadderValue δ v depth) := by
  change BranchFixed φ (constRoomDiscounts δ hδ0 hδ1).e₀
    (constRoomDiscounts δ hδ0 hδ1).e₁ (constRoomDiscounts δ hδ0 hδ1).e₂
    (detP G) (detR G) v (branchingLadderValue δ v depth)
  rw [branchFixed_iff_roomFixed G (constRoomDiscounts δ hδ0 hδ1) φ v]
  intro i
  have hq := branchingLadderValue_uniformFixed G depth hdepth (q := 0) (v := v) hδ1
  have hqi : selfRoomMap (constantProbability 0) δ δ δ
      (BranchingRankedRooms.outside G v (branchingLadderValue δ v depth) i)
      (branchingLadderValue δ v depth i) =
        branchingLadderValue δ v depth i := by
    simpa [UniformRoomFixed] using hq i
  unfold RoomFixed IsFixedPt
  simpa only [constRoomDiscounts, selfRoomMap_equal_discounts] using hqi

/-- The depth ladder is a `BranchFixed` point in the weighted branching box. -/
theorem ladder_mem_branchBox {ι : Type*} {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (depth : ι → ℕ) :
    (fun i => branchingLadderValue δ v depth i) ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact branchingLadderValue_mem_Icc hδ0 hδ1 depth i

/-- In equal-discount rooms the effective one-room slope is strictly below one. -/
theorem ladderSlope_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ladderSlope δ < 1 := by
  unfold ladderSlope
  rw [div_lt_one (two_sub_pos hδ1.le)]
  linarith

/-- For a ranked graph with equal discounts, the Dirac weighted system is a
weighted branching contraction with constant `ladderSlope δ`, independently of
the reading law `φ`. -/
theorem weightedBranchContraction_det_equalDiscounts
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) {φ : ℝ → ℝ} {δ v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : 0 < v) :
    WeightedBranchContraction φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v (ladderSlope δ) := by
  have hδle : δ ≤ 1 := hδ1.le
  have hslope0 : 0 ≤ ladderSlope δ := (ladderSlope_pos hδ0 hδle).le
  refine ⟨?_, ?_, hslope0, ladderSlope_lt_one hδ0 hδ1⟩
  · intro w hw
    exact branchMap_mem_branchBox hφ (fun _ => hδ0) (fun _ => hδle)
      (fun _ => hδ0) (fun _ => hδle) (fun _ => hδ0) (fun _ => hδle)
      (stochasticWeights_det G) hv hw
  · intro w w' hw hw'
    rw [dist_pi_le_iff (mul_nonneg hslope0 dist_nonneg)]
    intro i
    have hbi : branchMap φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
        (detP G) (detR G) v w i =
          roomValueMap δ (BranchingRankedRooms.outside G v w i) δ := by
      rw [branchMap_det_apply]
      exact selfRoomMap_equal_discounts φ
    have hbi' : branchMap φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
        (detP G) (detR G) v w' i =
          roomValueMap δ (BranchingRankedRooms.outside G v w' i) δ := by
      rw [branchMap_det_apply]
      exact selfRoomMap_equal_discounts φ
    rw [Real.dist_eq, hbi, hbi']
    have hdiff : roomValueMap δ (BranchingRankedRooms.outside G v w i) δ -
          roomValueMap δ (BranchingRankedRooms.outside G v w' i) δ =
        ladderSlope δ * (BranchingRankedRooms.outside G v w i -
          BranchingRankedRooms.outside G v w' i) := by
      unfold roomValueMap ladderSlope
      field_simp [(two_sub_pos hδle).ne']
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hslope0]
    apply mul_le_mul_of_nonneg_left _ hslope0
    cases hnext : G.next i with
    | none => simp [BranchingRankedRooms.outside, hnext]
    | some j =>
        simp only [BranchingRankedRooms.outside, hnext]
        rw [← Real.dist_eq]
        exact (dist_pi_le_iff dist_nonneg).1 le_rfl j

/-- Under a weighted contraction, the ranked depth ladder is the unique
`BranchFixed` point in the branching box. -/
theorem eq_branchingLadderValue_of_branchFixed_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (depth : ι → ℕ) (hdepth : RoomDepth G depth)
    {φ : ℝ → ℝ} {δ v K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcont : WeightedBranchContraction φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v K)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hfix : BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v w) :
    w = fun i => branchingLadderValue δ v depth i := by
  have hlad : BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v (fun i => branchingLadderValue δ v depth i) :=
    ladder_diracBranchFixed G depth hdepth hδ0 hδ1
  exact branchMap_fixedPoint_unique hcont hw (ladder_mem_branchBox hδ0 hδ1 depth)
    ((isFixedPt_branchMap_iff).2 hfix)
    ((isFixedPt_branchMap_iff).2 hlad)

/-- Equal-discount ranked rooms: the ladder is the unique room solution in the
box, proved through the weighted contraction theorem. -/
theorem eq_branchingLadderValue_of_roomFixed_equalDiscount
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (depth : ι → ℕ) (hdepth : RoomDepth G depth)
    {φ : ℝ → ℝ} {δ v : ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : 0 < v)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hfix : ∀ i, RoomFixed G φ (constRoomDiscounts δ hδ0 hδ1.le) v w i) :
    w = fun i => branchingLadderValue δ v depth i := by
  have hcont := weightedBranchContraction_det_equalDiscounts G hφ hδ0 hδ1 hv
  have hbf : BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v w := by
    have h := (branchFixed_iff_roomFixed G
      (constRoomDiscounts δ hδ0 hδ1.le) φ v w).2 hfix
    simpa [constRoomDiscounts] using h
  exact eq_branchingLadderValue_of_branchFixed_det G depth hdepth hδ0 hδ1.le
    hcont hw hbf

/-- Room-fixed form of the weighted ladder uniqueness theorem. -/
theorem eq_branchingLadderValue_of_roomFixed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (depth : ι → ℕ) (hdepth : RoomDepth G depth)
    {φ : ℝ → ℝ} {δ v K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcont : WeightedBranchContraction φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v K)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hfix : ∀ i, RoomFixed G φ (constRoomDiscounts δ hδ0 hδ1) v w i) :
    ∀ i, w i = 1 + (ladderSlope δ) ^ (depth i) * (v - 1) := by
  have hbf : BranchFixed φ (fun _ => δ) (fun _ => δ) (fun _ => δ)
      (detP G) (detR G) v w := by
    have := (branchFixed_iff_roomFixed G (constRoomDiscounts δ hδ0 hδ1) φ v w).2 hfix
    simpa [constRoomDiscounts] using this
  have heq := eq_branchingLadderValue_of_branchFixed_det G depth hdepth hδ0 hδ1
    hcont hw hbf
  intro i
  rw [heq]
  rfl

/-- If every room is terminal, the Dirac weights are homogeneous with successor
row sum zero. -/
theorem homogeneousWeights_det_of_all_terminal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (hnone : ∀ i, G.next i = none) :
    HomogeneousWeights (detP G) (detR G) 0 := by
  intro i
  have hsum : (∑ j, detP G i j) = 0 := by
    unfold detP
    rw [sum_diracP]
    simp [hnone i]
  have hr : detR G i = 1 := by
    unfold detR diracR
    simp [hnone i]
  refine ⟨hsum, ?_⟩
  rw [hr]
  norm_num

/-- All-terminal ranked graph with uniformly affine room maps: every weighted
fixed point in the box is the homogeneous value `1 + a * (v - 1)`. -/
theorem terminal_branchFixed_eq_homogeneousValue
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : RoomGraph ι) (hnone : ∀ i, G.next i = none)
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {a v K : ℝ}
    (hcont : WeightedBranchContraction φ e₀ e₁ e₂ (detP G) (detR G) v K)
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => a))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (hfix : BranchFixed φ e₀ e₁ e₂ (detP G) (detR G) v w) :
    w = fun _ : ι => homogeneousValue a 0 v :=
  eq_homogeneousValue_of_branchFixed hcont hAff
    (homogeneousWeights_det_of_all_terminal G hnone)
    ha0 ha1 (by norm_num) (by norm_num) hw hfix

end SafeAgents.OpenHier.WeightedDeterministicBridge

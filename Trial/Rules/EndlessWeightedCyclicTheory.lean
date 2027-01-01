import Trial.Rules.EndlessWeightedCyclicCoupling
import Trial.Rules.EndlessWeightedBranchingBanach

/-!
# Scalar and coupled theory of weighted cyclic level-reading rooms

The weighted cycle has no terminal state. Its scalar update is therefore the
weighted branching update with all terminal weights equal to zero. This file
proves the coupled/scalar correspondence, constructs canonical coupled
solutions, and transfers the weighted branching contraction theorem to the
cycle.
-/

namespace SafeAgents.OpenHier.WeightedCyclicTheory

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.CyclicLevelReadingKernel
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach
open SafeAgents.WholeLow

/-! ### The room-local weighted scalar system -/

/-- The room-local scalar map, with the expected successor value and the own
value explicit. -/
noncomputable def weightedCyclicRoomMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (i : Fin n) (outside own : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
    (expFactor 1 (d₂ i)) outside own

/-- All room-local self-reading equations for a weighted cycle. -/
def WeightedCyclicFixedPoints {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, weightedCyclicRoomMap φ d₁ d₂ d₀ i
    (weightedOutside P w i) (w i) = w i

/-- The simultaneous weighted cyclic update. -/
noncomputable def weightedCyclicProductMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => weightedCyclicRoomMap φ d₁ d₂ d₀ i (weightedOutside P w i) (w i)

theorem weightedCyclicFixedPoints_iff_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      IsFixedPt (weightedCyclicProductMap φ d₁ d₂ d₀ P) w := by
  rw [IsFixedPt, funext_iff]
  rfl

/-- Zero terminal weights turn the generic weighted branching update into the
weighted cyclic update. The parameter `v` is consequently irrelevant. -/
theorem weightedCyclicProductMap_eq_branchMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ) :
    weightedCyclicProductMap φ d₁ d₂ d₀ P =
      branchMap φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
        (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v := by
  funext w i
  simp [weightedCyclicProductMap, weightedCyclicRoomMap, branchMap,
    WeightedBranchingKernel.outside, weightedOutside, selfRoomMap]

/-- The fixed-point equations are the zero-terminal-weight `BranchFixed`
equations. -/
theorem weightedCyclicFixedPoints_iff_branchFixed {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      BranchFixed φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
        (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v w := by
  rw [weightedCyclicFixedPoints_iff_isFixedPt,
    weightedCyclicProductMap_eq_branchMap, isFixedPt_branchMap_iff]

/-- Row-stochastic cyclic weights are stochastic branching weights with zero
terminal weight. -/
theorem stochasticWeights_zero_of_weightedStochastic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P) :
    StochasticWeights P (fun _ => 0) := by
  refine ⟨hP.1, fun _ => le_rfl, ?_⟩
  intro i
  simpa using hP.2 i

/-- The all-ones vector is always a fixed point of a row-stochastic weighted
cycle, independently of `φ` and of the durations. -/
theorem weightedCyclicFixedPoints_one {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P (fun _ => 1) := by
  intro i
  have hout : weightedOutside P (fun _ : Fin n => (1 : ℝ)) i = 1 := by
    simp [weightedOutside, hP.2 i]
  rw [show weightedCyclicRoomMap φ d₁ d₂ d₀ i
      (weightedOutside P (fun _ : Fin n => (1 : ℝ)) i) 1 = 1 by
    rw [hout]
    simp [weightedCyclicRoomMap, selfRoomMap, roomValueMap]]

/-- A positive room-local weighted cyclic solution exists for every
row-stochastic successor matrix, with no hypotheses on `φ` or durations. -/
theorem weightedCyclicFixedPoints_exists_positive {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) :
    ∃ w : Fin n → ℝ, CyclicPositiveValues w ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
  exact ⟨fun _ => 1, cyclicPositiveValues_one,
    weightedCyclicFixedPoints_one φ d₁ d₂ d₀ hP⟩

/-! ### From a coupled solution to positive scalar fixed points -/

section ScalarBridge

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
  {P : Fin n → Fin n → ℝ} {v : ℝ}

/-- A scalar room equation is exactly the uniform-policy move recursion. -/
theorem weightedCyclic_room_move_eq {q : Fin n → ℝ} {w : Fin n → ℝ} (i : Fin n)
    (hsum : ∑ j, P i j = 1)
    (hstep : w i = mixedLowStep (q i) (d₁ i) (d₂ i) (d₀ i)
      (weightedOutside P w i) (w i)) :
    cyclicVals w (cyclicSit n i) = ∑ a ∈ (Finset.univ : Finset Bool),
      cyclicUniformPolicy (cyclicSit n i) a *
        (weightedCyclicData n q d₁ d₂ d₀ P v).lowAfter cyclicUnitCounts (cyclicVals w)
          (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] a := by
  rw [cyclicVals_sit, Fintype.sum_bool,
    weighted_lowAfter_room_false i (by rfl) hsum,
    weighted_lowAfter_room_true i (by rfl) (cyclicVals_sit w i)]
  have hout : (∑ j, P i j * cyclicVals w (cyclicSit n j)) = weightedOutside P w i := by
    simp only [weightedOutside, cyclicVals_sit]
  rw [hout]
  simp only [cyclicUniformPolicy]
  unfold mixedLowStep at hstep
  linear_combination hstep

/-- Every coupled weighted cycle gives positive low values satisfying all
room-local weighted scalar equations. -/
theorem weightedCyclicCoupled_fixedPoints
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P)
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) :
    CyclicPositiveValues (cyclicLowVals L) ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P (cyclicLowVals L) := by
  let w := cyclicLowVals L
  have hw : CyclicPositiveValues w := fun i => lowOf_pos 1 _
  have hlevel (i : Fin n) : levelL 1 (w i) = L (cyclicSit n i) := by
    dsimp [w, cyclicLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold WeightedCyclicCoupled weightedCyclicLevelData at hc
  have hc' : Coupled
      (weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v)
      (cyclicPlaces n) p V L := by
    simpa only [hlevel] using hc
  have hfixed : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
    intro i
    have hV : V () (cyclicSit n i) = 1 := weighted_counts_room hc' i
    have hp (a : Bool) : p (cyclicSit n i) a = 1 / 2 :=
      (hc'.rule (cyclicSit n i) (cyclicSit_mem n i)
        (weighted_moves_room i) a).trans (weighted_ruleOfLevels_eq_half i L a)
    have hmove := hc'.levels.move (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) []
      (cyclicSit_mem n i) (weighted_moves_room i)
    change w i = ∑ a ∈ (Finset.univ : Finset Bool), p (cyclicSit n i) a *
      (weightedCyclicData n (fun j => φ (levelL 1 (w j))) d₁ d₂ d₀ P v).lowAfter
        V (lowValues 1 L) (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] a at hmove
    rw [Fintype.sum_bool, hp false, hp true,
      weighted_lowAfter_room_false i hV (hP.2 i),
      weighted_lowAfter_room_true i hV
        (show lowValues 1 L (cyclicSit n i) = w i from rfl)] at hmove
    have hout : (∑ j, P i j * lowValues 1 L (cyclicSit n j)) = weightedOutside P w i := by
      rfl
    rw [hout] at hmove
    have hstep : w i = mixedLowStep (φ (levelL 1 (w i)))
        (d₁ i) (d₂ i) (d₀ i) (weightedOutside P w i) (w i) := by
      unfold mixedLowStep
      linear_combination hmove
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
    simpa only [weightedCyclicRoomMap] using hroom
  exact ⟨hw, hfixed⟩

/-- The policy at every room of a coupled weighted cycle is uniform. -/
theorem weightedCyclicCoupled_policy_room
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) (i : Fin n) (a : Bool) :
    p (cyclicSit n i) a = cyclicUniformPolicy (cyclicSit n i) a := by
  unfold WeightedCyclicCoupled weightedCyclicLevelData at hc
  simpa only [cyclicUniformPolicy] using
    (hc.rule (cyclicSit n i) (cyclicSit_mem n i)
      (weighted_moves_room i) a).trans (weighted_ruleOfLevels_eq_half i L a)

/-- The policy is uniform at every move situation in the room places. -/
theorem weightedCyclicCoupled_policy
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) :
    ∀ s ∈ cyclicPlaces n,
      (weightedCyclicLevelData n φ d₁ d₂ d₀ P v (fun i => L (cyclicSit n i))).Moves s →
      ∀ a, p s a = cyclicUniformPolicy s a := by
  intro s hs hm a
  obtain ⟨i, rfl⟩ := weighted_eq_moves hs hm
  exact weightedCyclicCoupled_policy_room hc i a

end ScalarBridge

/-! ### From positive scalar fixed points to a canonical coupled solution -/

section CoupledConstruction

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
  {P : Fin n → Fin n → ℝ} {v : ℝ}

/-- Positive weighted cyclic scalar fixed points give a steady uniform-policy
cycle. -/
theorem weightedCyclic_steady_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {w : Fin n → ℝ} (hw : CyclicPositiveValues w)
    (hfixed : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) :
    (weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v).Steady
      (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts (cyclicVals w) := by
  have hstep (i : Fin n) : w i = mixedLowStep (φ (levelL 1 (w i)))
      (d₁ i) (d₂ i) (d₀ i) (weightedOutside P w i) (w i) := by
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    apply (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1
    simpa only [weightedCyclicRoomMap] using hfixed i
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      exact le_rfl
    · intro g s hs μ hμ
      rw [weighted_no_hand hs] at hμ
      simp at hμ
    · intro g s hs hn he
      rw [weighted_no_edge hs] at he
      simp at he
    · intro g ix up hs hm
      obtain ⟨i, h⟩ := weighted_eq_moves hs hm
      cases h
      simp [cyclicUnitCounts, weightedCyclicData, weightedCyclicHierarchy,
        weightedCyclicModel]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
      rw [cyclicVals_sit]
      exact hw i
    · intro s hs μ hμ
      rw [weighted_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      rw [weighted_no_edge hs] at he
      simp at he
    · intro ix up hs hm
      obtain ⟨i, h⟩ := weighted_eq_moves hs hm
      cases h
      exact weightedCyclic_room_move_eq i (hP.2 i) (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := weighted_eq_moves hs hm
    cases h
    change 1 / 2 = (weightedCyclicData n (fun j => φ (levelL 1 (w j)))
      d₁ d₂ d₀ P v).ruleOf (cyclicVals w) (cyclicSit n i) a
    exact (weighted_ruleOf_eq_half i (cyclicVals w) a).symm

/-- The explicit canonical coupled weighted cycle associated with positive
scalar fixed points. -/
theorem weightedCyclicCoupled_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {w : Fin n → ℝ} (hw : CyclicPositiveValues w)
    (hfixed : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) :
    WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) := by
  have hs := weightedCyclic_steady_of_fixedPoints (v := v) hφ hd₁ hd₂ hP hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v)
    (by norm_num [weightedCyclicData, unitMetric]) (cyclicVals_pos hw) hs
  change Coupled (weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v)
    (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts
      (levelValues 1 (cyclicVals w)) at hc
  exact hc

/-- For canonical values, coupling is exactly the weighted cyclic scalar
system. -/
theorem weightedCyclicCoupled_canonical_iff
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {w : Fin n → ℝ} (hw : CyclicPositiveValues w) :
    WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) ↔ WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
  constructor
  · intro hc
    have h := weightedCyclicCoupled_fixedPoints hφ hd₁ hd₂ hP hc
    rw [cyclicLowVals_canonicalCyclicLevel hw] at h
    exact h.2
  · intro hfixed
    exact weightedCyclicCoupled_of_fixedPoints hφ hd₁ hd₂ hP hw hfixed

/-- Explicit canonical existence, with no continuity or Brouwer argument:
the all-ones vector is fixed for every row-stochastic successor matrix. -/
theorem weightedCyclicCoupled_exists_canonical
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) :
    ∃ w : Fin n → ℝ, CyclicPositiveValues w ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ∧
      WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
        (canonicalCyclicLevel w) := by
  exact ⟨fun _ => 1, cyclicPositiveValues_one,
    weightedCyclicFixedPoints_one φ d₁ d₂ d₀ hP,
    weightedCyclicCoupled_of_fixedPoints hφ hd₁ hd₂ hP cyclicPositiveValues_one
      (weightedCyclicFixedPoints_one φ d₁ d₂ d₀ hP)⟩

/-- Existence of some coupled policy, counts and levels for the weighted cycle. -/
theorem weightedCyclicCoupled_exists
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) :
    ∃ p V L, WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L := by
  obtain ⟨w, hw, hfixed, hc⟩ := weightedCyclicCoupled_exists_canonical hφ hd₁ hd₂ hP
  exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w, hc⟩

/-- Coupled existence is equivalent to existence of a positive weighted cyclic
scalar solution. -/
theorem weightedCyclicCoupled_exists_iff_positive_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) :
    (∃ p V L, WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) ↔
      ∃ w : Fin n → ℝ, CyclicPositiveValues w ∧
        WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := weightedCyclicCoupled_fixedPoints hφ hd₁ hd₂ hP hc
    exact ⟨cyclicLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w,
      weightedCyclicCoupled_of_fixedPoints hφ hd₁ hd₂ hP hw hfixed⟩

/-- Every coupled weighted cycle has unit goal count on all its places. -/
theorem weightedCyclicCoupled_counts_eq_one
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) : V () s = 1 := by
  unfold WeightedCyclicCoupled weightedCyclicLevelData at hc
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  exact weighted_counts_room hc i

end CoupledConstruction

/-! ### Contraction, uniqueness, and Picard convergence -/

/-- A weighted cyclic contraction is the generic weighted branching
contraction with zero terminal weights and duration discounts `expFactor`. -/
abbrev WeightedCyclicContraction {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v K : ℝ) : Prop :=
  WeightedBranchContraction φ (fun i => expFactor 1 (d₀ i))
    (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i))
    P (fun _ => 0) v K

/-- The generic local `branchLip` estimate specializes to a weighted cyclic
contraction. -/
theorem weightedCyclicContraction_of_branchLip {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀0 : ∀ i, 0 ≤ d₀ i) (hd₁0 : ∀ i, 0 ≤ d₁ i) (hd₂0 : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) (hv : 0 < v)
    (hL0 : 0 ≤ L) (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) P v L i ≤ K)
    (hK0 : 0 ≤ K) (hK1 : K < 1) :
    WeightedCyclicContraction φ d₁ d₂ d₀ P v K := by
  apply weightedBranchContraction_of_branchLip hφ
    (fun i => expFactor_pos 1 (d₀ i)) (fun i => expFactor_one_le_one (hd₀0 i))
    (fun i => expFactor_pos 1 (d₁ i)) (fun i => expFactor_one_le_one (hd₁0 i))
    (fun i => expFactor_pos 1 (d₂ i)) (fun i => expFactor_one_le_one (hd₂0 i))
    (stochasticWeights_zero_of_weightedStochastic hP) hv hL0 hLall hbound hK0 hK1

/-- A strict weighted branching contraction has at most one weighted cyclic
fixed point in its box. -/
theorem weightedCyclicFixedPoints_unique_in_box {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    {w w' : Fin n → ℝ} (hw : w ∈ branchBox (ι := Fin n) v)
    (hw' : w' ∈ branchBox (ι := Fin n) v)
    (hfix : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w)
    (hfix' : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w') : w = w' := by
  apply branchFixed_unique_in_box hcont hw hw'
  · exact (weightedCyclicFixedPoints_iff_branchFixed (v := v)).1 hfix
  · exact (weightedCyclicFixedPoints_iff_branchFixed (v := v)).1 hfix'

/-- Banach Picard iteration for the weighted cyclic product map, transferred
from the zero-terminal-weight weighted branching map. -/
theorem weightedCyclicProductMap_picard {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ branchBox (ι := Fin n) v) :
    ∃ z ∈ branchBox (ι := Fin n) v,
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P z ∧
      Tendsto (fun k : ℕ => (weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k] z0)
        atTop (𝓝 z) ∧
      (∀ k : ℕ, dist ((weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k] z0) z ≤
        dist z0 (weightedCyclicProductMap φ d₁ d₂ d₀ P z0) * K ^ k / (1 - K)) ∧
      (∀ k : ℕ, dist ((weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k] z0) z ≤
        dist ((weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k] z0)
          ((weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ branchBox (ι := Fin n) v,
        WeightedCyclicFixedPoints φ d₁ d₂ d₀ P z' → z' = z) := by
  obtain ⟨z, hz, hfix, hbf, htend, ha, hb, huniq⟩ := branchMap_picard hcont z0 hz0
  refine ⟨z, hz, (weightedCyclicFixedPoints_iff_branchFixed (v := v)).2 hbf,
    ?_, ?_, ?_, ?_⟩
  · simpa only [weightedCyclicProductMap_eq_branchMap φ d₁ d₂ d₀ P v] using htend
  · simpa only [weightedCyclicProductMap_eq_branchMap φ d₁ d₂ d₀ P v] using ha
  · simpa only [weightedCyclicProductMap_eq_branchMap φ d₁ d₂ d₀ P v] using hb
  · intro z' hz' hfixed'
    apply huniq z' hz'
    exact isFixedPt_branchMap_iff.2
      ((weightedCyclicFixedPoints_iff_branchFixed (v := v)).1 hfixed')

/-- Since the all-ones vector is fixed and belongs to every branching box, a
strict box contraction forces every fixed point in that box to be all ones. -/
theorem weightedCyclicFixedPoints_eq_one_of_contraction {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hP : WeightedStochastic P)
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    {w : Fin n → ℝ} (hw : w ∈ branchBox (ι := Fin n) v)
    (hfix : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) : w = (fun _ => 1) := by
  exact weightedCyclicFixedPoints_unique_in_box hcont hw (one_mem_branchBox v) hfix
    (weightedCyclicFixedPoints_one φ d₁ d₂ d₀ hP)

/-- Under a strict box contraction, Picard iteration from every point of the
box converges to the all-ones solution. -/
theorem weightedCyclicProductMap_picard_tendsto_one {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hP : WeightedStochastic P)
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ branchBox (ι := Fin n) v) :
    Tendsto (fun k : ℕ => (weightedCyclicProductMap φ d₁ d₂ d₀ P)^[k] z0)
      atTop (𝓝 (fun _ : Fin n => (1 : ℝ))) := by
  obtain ⟨z, hz, hfixed, htend, _⟩ := weightedCyclicProductMap_picard hcont z0 hz0
  have hz1 : z = (fun _ : Fin n => (1 : ℝ)) :=
    weightedCyclicFixedPoints_eq_one_of_contraction hP hcont hz hfixed
  rwa [hz1] at htend

/-! ### Uniqueness of coupled solutions on the room places -/

/-- Positive-product box contraction gives uniqueness of all coupled low
values whose room vectors lie in that box. -/
theorem weightedCyclicCoupled_unique_values_in_box {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P)
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ} {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    (hc' : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p' V' L')
    (hw : cyclicLowVals L ∈ branchBox (ι := Fin n) v)
    (hw' : cyclicLowVals L' ∈ branchBox (ι := Fin n) v) :
    cyclicLowVals L = cyclicLowVals L' := by
  obtain ⟨_, hfixed⟩ := weightedCyclicCoupled_fixedPoints hφ hd₁ hd₂ hP hc
  obtain ⟨_, hfixed'⟩ := weightedCyclicCoupled_fixedPoints hφ hd₁ hd₂ hP hc'
  exact weightedCyclicFixedPoints_unique_in_box hcont hw hw' hfixed hfixed'

/-- Box contraction gives uniqueness of levels and counts on all places and of
the policy at every room, for coupled solutions whose low values lie in the
box. -/
theorem weightedCyclicCoupled_unique_on_places_in_box {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P)
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K)
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ} {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    (hc' : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p' V' L')
    (hw : cyclicLowVals L ∈ branchBox (ι := Fin n) v)
    (hw' : cyclicLowVals L' ∈ branchBox (ι := Fin n) v) :
    (∀ s ∈ cyclicPlaces n, L s = L' s) ∧
      (∀ s ∈ cyclicPlaces n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (cyclicSit n i) a = p' (cyclicSit n i) a) := by
  have hlow := weightedCyclicCoupled_unique_values_in_box hφ hd₁ hd₂ hP hcont
    hc hc' hw hw'
  have hlevel (i : Fin n) : L (cyclicSit n i) = L' (cyclicSit n i) := by
    exact lowOf_inj one_ne_zero (congrFun hlow i)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
    exact hlevel i
  · intro s hs
    rw [weightedCyclicCoupled_counts_eq_one hc hs,
      weightedCyclicCoupled_counts_eq_one hc' hs]
  · intro i a
    exact (weightedCyclicCoupled_policy_room hc i a).trans
      (weightedCyclicCoupled_policy_room hc' i a).symm

end SafeAgents.OpenHier.WeightedCyclicTheory

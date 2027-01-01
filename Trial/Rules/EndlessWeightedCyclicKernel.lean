import Trial.Rules.EndlessWeightedCyclicCoupling

/-!
# Weighted multi-successor cyclic level-reading rooms: scalar kernel

This file completes the coupled-model correspondence for the weighted cyclic
room of `EndlessWeightedCyclicCoupling`.  Staying in room `i` mixes two
duration-selected point masses with the level-read weight `φ (L i)`, while
leaving uses duration `d₀ i` and moves to successor room `j` with weight
`P i j`.  The scalar system is a weighted branching room with zero terminal
weight.

Main contents:
* the weighted cyclic scalar map `weightedCyclicProductMap` and room-local
  equations `WeightedCyclicFixedPoints`, together with their equivalence to
  `branchMap` and to the explicit duration-discounted `mixedLowStep` equation;
* coupled solutions yield positive room-local weighted fixed points;
* positive room-local weighted fixed points yield canonical coupled solutions,
  giving the canonical iff and existence iff statements;
* policy, count and monotonicity lemmas.
-/

namespace SafeAgents.OpenHier.WeightedCyclicKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.CyclicLevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.WholeLow

/-! ### The weighted cyclic scalar system -/

/-- Positive room values on a weighted cyclic room. -/
def WeightedCyclicPositive {n : ℕ} (w : Fin n → ℝ) : Prop := ∀ i, 0 < w i

/-- The room-local weighted cyclic scalar map, with the successor expectation
`outside` and own value `own` explicit. -/
noncomputable def weightedCyclicRoomMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (i : Fin n) (outside own : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
    (expFactor 1 (d₂ i)) outside own

/-- All room-local self-reading equations of the weighted cycle.  Room `i`
reads its own level through `φ` and averages successor room values with the
row `P i`. -/
def WeightedCyclicFixedPoints {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    weightedCyclicRoomMap φ d₁ d₂ d₀ i (weightedOutside P w i) (w i) = w i

/-- The simultaneous weighted cyclic product map on room value vectors. -/
noncomputable def weightedCyclicProductMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => weightedCyclicRoomMap φ d₁ d₂ d₀ i (weightedOutside P w i) (w i)

theorem weightedCyclicFixedPoints_iff_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      IsFixedPt (weightedCyclicProductMap φ d₁ d₂ d₀ P) w := by
  rw [IsFixedPt, funext_iff]
  rfl

/-- The weighted cyclic product map is the weighted branching map with zero
terminal weight. -/
theorem weightedCyclicProductMap_eq_branchMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    weightedCyclicProductMap φ d₁ d₂ d₀ P =
      branchMap φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
        (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) 0 := by
  funext w i
  simp [weightedCyclicProductMap, weightedCyclicRoomMap, branchMap, outside,
    weightedOutside]

/-- Row-stochastic successor weights are stochastic branching weights with zero
terminal weight. -/
theorem stochasticWeights_of_weightedStochastic {n : ℕ} {P : Fin n → Fin n → ℝ}
    (h : WeightedStochastic P) :
    StochasticWeights P (fun _ : Fin n => (0 : ℝ)) :=
  ⟨h.1, fun _ => le_rfl, fun i => by simpa using h.2 i⟩

/-- The all-ones vector is always a weighted cyclic fixed point: every successor
expectation of the constant-one family is one. -/
theorem weightedCyclicFixedPoints_one {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hsum : ∀ i, ∑ j, P i j = 1) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P (fun _ : Fin n => 1) := by
  intro i
  have hout : weightedOutside P (fun _ : Fin n => (1 : ℝ)) i = 1 := by
    simp [weightedOutside, hsum i]
  simp [weightedCyclicRoomMap, selfRoomMap, roomValueMap, hout]

theorem weightedCyclicPositive_one {n : ℕ} :
    WeightedCyclicPositive (fun _ : Fin n => (1 : ℝ)) := fun _ => zero_lt_one

/-- The scalar fixed-point equations are equivalent to the explicit
duration-discounted `mixedLowStep` equations of the weighted room. -/
theorem weightedCyclicFixedPoints_iff_mixedLowStep {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      ∀ i : Fin n,
        w i = mixedLowStep (φ (levelL 1 (w i))) (d₁ i) (d₂ i) (d₀ i)
          (weightedOutside P w i) (w i) := by
  constructor
  · intro h i
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom : selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) = w i := by
      simpa only [weightedCyclicRoomMap] using h i
    exact (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1 hroom
  · intro h i
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 (h i)
    simpa only [weightedCyclicRoomMap] using hroom

/-! ### From coupled weighted solutions to scalar fixed points -/

section ScalarBridge

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
  {v : ℝ}

/-- A weighted scalar room equation is exactly the uniform-policy move
recursion of the weighted cyclic model. -/
theorem weightedCyclic_room_move_eq
    (hsum : ∀ i, ∑ j, P i j = 1) {w : Fin n → ℝ} (i : Fin n)
    (hstep : w i = mixedLowStep (φ (levelL 1 (w i))) (d₁ i) (d₂ i) (d₀ i)
      (weightedOutside P w i) (w i)) :
    cyclicVals w (cyclicSit n i) = ∑ a ∈ (Finset.univ : Finset Bool),
      cyclicUniformPolicy (cyclicSit n i) a *
        (weightedCyclicData n (fun j => φ (levelL 1 (w j))) d₁ d₂ d₀ P v).lowAfter
          cyclicUnitCounts (cyclicVals w)
          (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] a := by
  rw [cyclicVals_sit, Fintype.sum_bool,
    weighted_lowAfter_room_false (q := fun j => φ (levelL 1 (w j))) i
      (by rfl) (hsum i),
    weighted_lowAfter_room_true (q := fun j => φ (levelL 1 (w j))) i
      (by rfl) (cyclicVals_sit w i)]
  simp only [cyclicVals_sit, cyclicUniformPolicy]
  unfold mixedLowStep at hstep
  simp only [weightedOutside] at hstep ⊢
  linear_combination hstep

/-- Every coupled weighted cycle gives positive low values satisfying all
room-local weighted scalar equations. -/
theorem weightedCoupled_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) :
    WeightedCyclicPositive (cyclicLowVals L) ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P (cyclicLowVals L) := by
  let w := cyclicLowVals L
  have hw : WeightedCyclicPositive w := fun i => lowOf_pos 1 _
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
      weighted_lowAfter_room_false i hV (hsw.2 i),
      weighted_lowAfter_room_true i hV
        (show lowValues 1 L (cyclicSit n i) = w i from rfl)] at hmove
    have hsumW : (∑ j : Fin n, P i j * lowValues 1 L (cyclicSit n j)) =
        ∑ j : Fin n, P i j * w j := rfl
    rw [hsumW] at hmove
    have hstep : w i = mixedLowStep (φ (levelL 1 (w i)))
        (d₁ i) (d₂ i) (d₀ i) (weightedOutside P w i) (w i) := by
      unfold mixedLowStep weightedOutside
      linear_combination hmove
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
    simpa only [WeightedCyclicFixedPoints, weightedCyclicRoomMap, w] using hroom
  exact ⟨hw, hfixed⟩

/-- The policy at every room of a coupled weighted cycle is uniform. -/
theorem weightedCoupled_policy_room
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    (i : Fin n) (a : Bool) :
    p (cyclicSit n i) a = cyclicUniformPolicy (cyclicSit n i) a := by
  unfold WeightedCyclicCoupled weightedCyclicLevelData at hc
  simpa only [cyclicUniformPolicy] using
    (hc.rule (cyclicSit n i) (cyclicSit_mem n i) (weighted_moves_room i) a).trans
      (weighted_ruleOfLevels_eq_half i L a)

/-- Every coupled weighted cycle has unit goal count on all its places. -/
theorem weightedCoupled_counts_eq_one
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) : V () s = 1 := by
  unfold WeightedCyclicCoupled weightedCyclicLevelData at hc
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  exact weighted_counts_room hc i

end ScalarBridge

/-! ### From positive scalar fixed points to coupled solutions -/

section CoupledConstruction

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
  {v : ℝ}

/-- Positive weighted cyclic scalar fixed points give a steady uniform-policy
weighted cycle. -/
theorem weightedCyclic_steady_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    {w : Fin n → ℝ} (hw : WeightedCyclicPositive w)
    (hfixed : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) :
    (weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v).Steady
      (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts (cyclicVals w) := by
  have hstep (i : Fin n) : w i = mixedLowStep (φ (levelL 1 (w i)))
      (d₁ i) (d₂ i) (d₀ i) (weightedOutside P w i) (w i) := by
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
        (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom : selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) = w i := by
      simpa only [weightedCyclicRoomMap] using hfixed i
    exact (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1 hroom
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
      exact weightedCyclic_room_move_eq (fun j => hsw.2 j) i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := weighted_eq_moves hs hm
    cases h
    change 1 / 2 = (weightedCyclicData n (fun j => φ (levelL 1 (w j)))
      d₁ d₂ d₀ P v).ruleOf (cyclicVals w) (cyclicSit n i) a
    exact (weighted_ruleOf_eq_half i (cyclicVals w) a).symm

/-- The explicit canonical coupled weighted cycle associated with positive
scalar fixed points. -/
theorem weightedCoupled_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    {w : Fin n → ℝ} (hw : WeightedCyclicPositive w)
    (hfixed : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w) :
    WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) := by
  have hs := weightedCyclic_steady_of_fixedPoints (v := v) hφ hd₁ hd₂ hsw hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v)
    (by norm_num [weightedCyclicData, unitMetric]) (cyclicVals_pos hw) hs
  change Coupled (weightedCyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ P v)
    (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts
      (levelValues 1 (cyclicVals w)) at hc
  exact hc

/-- Low values recover the room family used to build canonical levels. -/
theorem weightedCyclicLowVals_canonicalCyclicLevel {w : Fin n → ℝ}
    (hw : WeightedCyclicPositive w) :
    cyclicLowVals (canonicalCyclicLevel w) = w := by
  funext i
  exact (congrFun (lowValues_canonicalCyclicLevel hw) (cyclicSit n i)).trans
    (cyclicVals_sit w i)

/-- For canonical values, coupling is exactly the weighted cyclic scalar
system. -/
theorem weightedCoupled_canonical_iff
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    {w : Fin n → ℝ} (hw : WeightedCyclicPositive w) :
    WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) ↔ WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
  constructor
  · intro hc
    have h := weightedCoupled_fixedPoints hφ hd₁ hd₂ hsw hc
    rw [weightedCyclicLowVals_canonicalCyclicLevel hw] at h
    exact h.2
  · intro hfixed
    exact weightedCoupled_of_fixedPoints hφ hd₁ hd₂ hsw hw hfixed

/-- Explicit canonical existence, with no continuity or Brouwer argument
needed: the all-ones room vector is fixed for every stochastic successor
matrix. -/
theorem weightedCoupled_exists_canonical
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P) :
    ∃ w : Fin n → ℝ, WeightedCyclicPositive w ∧
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ∧
      WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
        (canonicalCyclicLevel w) := by
  have hfix : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P (fun _ => 1) :=
    weightedCyclicFixedPoints_one φ d₁ d₂ d₀ hsw.2
  exact ⟨fun _ => 1, weightedCyclicPositive_one, hfix,
    weightedCoupled_of_fixedPoints hφ hd₁ hd₂ hsw weightedCyclicPositive_one hfix⟩

/-- Existence of some coupled weighted policy, counts and levels. -/
theorem weightedCoupled_exists
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P) :
    ∃ p V L, WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L := by
  obtain ⟨w, hw, hfixed, hc⟩ :=
    weightedCoupled_exists_canonical hφ hd₁ hd₂ hsw
  exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w, hc⟩

/-- Coupled weighted existence is equivalent to existence of a positive
weighted cyclic scalar solution. -/
theorem weightedCoupled_exists_iff_positive_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P) :
    (∃ p V L, WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) ↔
      ∃ w : Fin n → ℝ, WeightedCyclicPositive w ∧
        WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := weightedCoupled_fixedPoints hφ hd₁ hd₂ hsw hc
    exact ⟨cyclicLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w,
      weightedCoupled_of_fixedPoints hφ hd₁ hd₂ hsw hw hfixed⟩


/-- The scalar fixed point equation in explicit duration-discounted fractional
form. -/
theorem weightedCyclicFixedPoints_iff_discounted {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      ∀ i : Fin n,
        w i = 1 + expFactor 1 (d₀ i) * (weightedOutside P w i - 1) /
          (2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) (w i)) := by
  constructor
  · intro h i
    have hi : selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) = w i := by
      simpa only [weightedCyclicRoomMap] using h i
    unfold selfRoomMap roomValueMap at hi
    exact hi.symm
  · intro h i
    have hi := h i
    unfold weightedCyclicRoomMap selfRoomMap roomValueMap
    exact hi.symm

/-- Every coupled weighted solution agrees on all cyclic places with the
canonical coupled solution generated by its own low values. -/
theorem weightedCoupled_canonical_of_solution
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L) :
    WeightedCyclicCoupled n φ d₁ d₂ d₀ P v cyclicUniformPolicy cyclicUnitCounts
        (canonicalCyclicLevel (cyclicLowVals L)) ∧
      (∀ s ∈ cyclicPlaces n,
        canonicalCyclicLevel (cyclicLowVals L) s = L s) ∧
      (∀ s ∈ cyclicPlaces n, cyclicUnitCounts () s = V () s) ∧
      (∀ i : Fin n, ∀ a, cyclicUniformPolicy (cyclicSit n i) a =
        p (cyclicSit n i) a) := by
  obtain ⟨hw, hfixed⟩ := weightedCoupled_fixedPoints hφ hd₁ hd₂ hsw hc
  refine ⟨weightedCoupled_of_fixedPoints hφ hd₁ hd₂ hsw hw hfixed, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
    have hval : cyclicLowVals L i = lowOf 1 (L (cyclicSit n i)) := rfl
    have hcan : canonicalCyclicLevel (cyclicLowVals L) (cyclicSit n i) =
        levelL 1 (cyclicLowVals L i) := rfl
    rw [hcan, hval]
    exact levelL_lowOf one_ne_zero _
  · intro s hs
    exact (weightedCoupled_counts_eq_one hc hs).symm
  · intro i a
    exact (weightedCoupled_policy_room hc i a).symm

/-- Transfer scalar uniqueness on positive vectors to uniqueness of coupled low
values. -/
theorem weightedCoupled_unique_values_of_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    (huniq : ∀ w w' : Fin n → ℝ,
      WeightedCyclicPositive w → WeightedCyclicPositive w' →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w' → w = w')
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    (hc' : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p' V' L') :
    cyclicLowVals L = cyclicLowVals L' := by
  obtain ⟨hw, hfixed⟩ := weightedCoupled_fixedPoints hφ hd₁ hd₂ hsw hc
  obtain ⟨hw', hfixed'⟩ := weightedCoupled_fixedPoints hφ hd₁ hd₂ hsw hc'
  exact huniq _ _ hw hw' hfixed hfixed'

/-- Transfer scalar uniqueness on positive vectors to uniqueness of levels,
counts and policy on all cyclic places. -/
theorem weightedCoupled_unique_on_places_of_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P)
    (huniq : ∀ w w' : Fin n → ℝ,
      WeightedCyclicPositive w → WeightedCyclicPositive w' →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w' → w = w')
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L)
    (hc' : WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p' V' L') :
    (∀ s ∈ cyclicPlaces n, L s = L' s) ∧
      (∀ s ∈ cyclicPlaces n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (cyclicSit n i) a = p' (cyclicSit n i) a) := by
  have hlow := weightedCoupled_unique_values_of_scalar_unique
    hφ hd₁ hd₂ hsw huniq hc hc'
  have hlevel (i : Fin n) : L (cyclicSit n i) = L' (cyclicSit n i) := by
    have hcongr := congrFun hlow i
    exact lowOf_inj one_ne_zero hcongr
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
    exact hlevel i
  · intro s hs
    rw [weightedCoupled_counts_eq_one hc hs, weightedCoupled_counts_eq_one hc' hs]
  · intro i a
    exact (weightedCoupled_policy_room hc i a).trans
      (weightedCoupled_policy_room hc' i a).symm


/-- Coupled low-value uniqueness is equivalent to scalar fixed-point uniqueness
on positive room vectors, via the canonical coupled construction. -/
theorem weightedCoupled_lowValues_unique_iff_scalar_unique
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (hd₂ : ∀ i, 0 ≤ d₂ i) (hsw : WeightedStochastic P) :
    (∀ (p p' : Sit Unit (CyclicRoom n) → Bool → ℝ)
       (V V' : Unit → Sit Unit (CyclicRoom n) → ℝ)
       (L L' : Sit Unit (CyclicRoom n) → ℝ),
      WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p V L →
      WeightedCyclicCoupled n φ d₁ d₂ d₀ P v p' V' L' →
      cyclicLowVals L = cyclicLowVals L') ↔
    (∀ w w' : Fin n → ℝ,
      WeightedCyclicPositive w → WeightedCyclicPositive w' →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w →
      WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w' → w = w') := by
  constructor
  · intro hcuniq w w' hw hw' hf hf'
    have h1 := weightedCoupled_of_fixedPoints (v := v) hφ hd₁ hd₂ hsw hw hf
    have h2 := weightedCoupled_of_fixedPoints (v := v) hφ hd₁ hd₂ hsw hw' hf'
    have hlow := hcuniq _ _ _ _ _ _ h1 h2
    rw [← weightedCyclicLowVals_canonicalCyclicLevel hw,
      ← weightedCyclicLowVals_canonicalCyclicLevel hw']
    exact hlow
  · intro hscalar p p' V V' L L' hc hc'
    exact weightedCoupled_unique_values_of_scalar_unique (v := v)
      hφ hd₁ hd₂ hsw hscalar hc hc'

end CoupledConstruction

end SafeAgents.OpenHier.WeightedCyclicKernel

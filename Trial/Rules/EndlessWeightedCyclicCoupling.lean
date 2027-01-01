import Trial.Rules.EndlessCyclicLevelReadingKernel
import Trial.Rules.EndlessWeightedBranching
import Trial.Rules.EndlessWeightedBranchingBanach
import Trial.Rules.EndlessWeightedBranchingOrderSharpness

/-!
# Coupled rooms on a finite cycle with stochastic successor weights

This file extends the deterministic cyclic level-reading model of
`EndlessCyclicLevelReadingKernel` by allowing the leaving action to move to a
stochastic successor room according to a row-stochastic matrix `P`.  The
staying action still mixes the two level-selected durations.  We transfer the
usual coupled-to-scalar bridge, construct the canonical coupled solution from
the all-ones vector, prove coupled uniqueness from a contraction hypothesis,
and record the zero-duration non-uniqueness example.  The scalar product map is
the weighted branching map with zero terminal weight, so the contraction and
order results for weighted multi-successor rooms apply directly.
-/

namespace SafeAgents.OpenHier.WeightedCyclicCoupling

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.CyclicLevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.WholeLow

/-! ### Weighted cyclic data -/

/-- The two-action model on a finite cycle of rooms.  Staying in room `i`
mixes two durations with weight `q i`; leaving uses duration `d₀ i` and lands
in room `j` with weight `P i j`. -/
noncomputable def weightedCyclicModel (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) : WayModel ℝ ℝ Unit Unit Bool (Fin n) where
  terminal _ := false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf i a :=
    match a with
    | true => q i • Meas.pure (d₁ i, i) + (1 - q i) • Meas.pure (d₂ i, i)
    | false => ∑ j : Fin n, P i j • Meas.pure (d₀ i, j)
  rank _ := 1

/-- The one-model hierarchy of the weighted cycle. -/
noncomputable def weightedCyclicHierarchy (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) : Hierarchy ℝ ℝ Unit Unit Bool Unit (CyclicRoom n) where
  model _ := weightedCyclicModel n q d₁ d₂ d₀ P
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data for the weighted cycle; `v` is retained only for
uniformity with the chain and cycle APIs. -/
noncomputable def weightedCyclicData (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit (CyclicRoom n) where
  base := weightedCyclicHierarchy n q d₁ d₂ d₀ P
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- Level-reading data for self-reading rooms: the staying mixture weight in
room `i` is `φ` applied to the level at room `i`. -/
noncomputable def weightedCyclicLevelData (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ) (x : Fin n → ℝ) :
    OpenHier Unit Unit Bool Unit (CyclicRoom n) :=
  weightedCyclicData n (fun i => φ (x i)) d₁ d₂ d₀ P v

/-- Coupled solutions of the weighted cyclic room system. -/
def WeightedCyclicCoupled (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (p : Sit Unit (CyclicRoom n) → Bool → ℝ)
    (V : Unit → Sit Unit (CyclicRoom n) → ℝ)
    (L : Sit Unit (CyclicRoom n) → ℝ) : Prop :=
  Coupled (weightedCyclicLevelData n φ d₁ d₂ d₀ P v (fun i => L (cyclicSit n i)))
    (cyclicPlaces n) p V L

/-- Stochastic successor weights: nonnegative rows summing to one. -/
def WeightedStochastic {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1)

/-- The expected successor low value under the row weights `P`. -/
noncomputable def weightedOutside {n : ℕ} (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, P i j * w j

/-! ### Weighted expectation of a finite mixture of point masses -/

theorem expect_sum_smul_pure_fun {ι : Type} (s : Finset ι) (P : ι → ℝ)
    (d : ℝ) (f : ℝ × ι → ℝ) :
    Meas.expect (∑ j ∈ s, P j • Meas.pure (d, j) : Meas ℝ (ℝ × ι)) f =
      ∑ j ∈ s, P j * f (d, j) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [Meas.expect]
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Meas.expect_add,
      Meas.expect_smul, Meas.expect_pure, ih]
    simp [smul_eq_mul]

theorem expect_weighted_pure_fun {ι : Type} [Fintype ι] (P : ι → ℝ)
    (d : ℝ) (f : ℝ × ι → ℝ) :
    Meas.expect (∑ j, P j • Meas.pure (d, j) : Meas ℝ (ℝ × ι)) f =
      ∑ j, P j * f (d, j) := by
  simpa using (expect_sum_smul_pure_fun (Finset.univ : Finset ι) P d f)

/-! ### Finite-model equations -/

section FiniteModelLemmas

variable {n : ℕ} {q d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}

theorem weighted_no_hand {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).base.hand s = none := by
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  simp [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel,
    hand, enterStep, exitStep, cyclicSit]

theorem weighted_moves_room (i : Fin n) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).Moves (cyclicSit n i) := by
  constructor
  · exact weighted_no_hand (cyclicSit_mem n i)
  · simp [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel,
      atEdge, cyclicSit]

theorem weighted_eq_moves {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n)
    (hm : (weightedCyclicData n q d₁ d₂ d₀ P v).Moves s) :
    ∃ i : Fin n, s = cyclicSit n i :=
  eq_cyclicSit_of_mem hs

theorem weighted_no_edge {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).base.atEdge s = false := by
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  simp [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel,
    atEdge, cyclicSit]

theorem weighted_counts_room {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : Coupled (weightedCyclicData n q d₁ d₂ d₀ P v) (cyclicPlaces n) p V L)
    (i : Fin n) :
    V () (cyclicSit n i) = 1 := by
  have h := hc.counts.move () (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) []
    (cyclicSit_mem n i) (weighted_moves_room i)
  simpa [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel, cyclicSit] using h

theorem weighted_powerOf_eq_zero {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {i : Fin n} (hV : V () (cyclicSit n i) = 1) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).powerOf V (cyclicSit n i) = 0 := by
  show -(1 / (1 : ℝ)) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(1 * levelI 1 (V h (cyclicSit n i))))) = 0
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  norm_num [levelI, hV]

theorem weighted_ruleOfLevels_eq_half (i : Fin n)
    (L : Sit Unit (CyclicRoom n) → ℝ) (a : Bool) :
    ruleOfLevels (weightedCyclicData n q d₁ d₂ d₀ P v) L (cyclicSit n i) a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, weightedCyclicData, weightedCyclicHierarchy,
    weightedCyclicModel, unitMetric, softRule, cyclicSit]

theorem weighted_ruleOf_eq_half (i : Fin n) (W : Sit Unit (CyclicRoom n) → ℝ) (a : Bool) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).ruleOf W (cyclicSit n i) a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, weightedCyclicData, weightedCyclicHierarchy,
    weightedCyclicModel, unitMetric, softRule, cyclicSit]

/-- The staying action contributes the level-selected two-point mixture. -/
theorem weighted_lowAfter_room_true {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {W : Sit Unit (CyclicRoom n) → ℝ} {w : ℝ} (i : Fin n)
    (hV : V () (cyclicSit n i) = 1) (hW : W (cyclicSit n i) = w) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).lowAfter V W
      (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] true =
        q i * (stayExp 1 (d₁ i) + expFactor 1 (d₁ i) * w) +
          (1 - q i) * (stayExp 1 (d₂ i) + expFactor 1 (d₂ i) * w) := by
  unfold OpenHier.lowAfter
  rw [show (weightedCyclicData n q d₁ d₂ d₀ P v).powerOf V (⟨(), i⟩ :: []) = 0 from
    weighted_powerOf_eq_zero hV]
  have hW' : W [⟨(), i⟩] = w := hW
  simp [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, cyclicSit, hW']

/-- The leaving action averages the successor room values under `P`. -/
theorem weighted_lowAfter_room_false {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {W : Sit Unit (CyclicRoom n) → ℝ} (i : Fin n)
    (hV : V () (cyclicSit n i) = 1)
    (hsum : ∑ j, P i j = 1) :
    (weightedCyclicData n q d₁ d₂ d₀ P v).lowAfter V W
      (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] false =
        stayExp 1 (d₀ i) +
          expFactor 1 (d₀ i) * ∑ j, P i j * W (cyclicSit n j) := by
  unfold OpenHier.lowAfter
  rw [show (weightedCyclicData n q d₁ d₂ d₀ P v).powerOf V (⟨(), i⟩ :: []) = 0 from
    weighted_powerOf_eq_zero hV]
  simp only [weightedCyclicData, weightedCyclicHierarchy, weightedCyclicModel, unitMetric]
  rw [expect_weighted_pure_fun]
  simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul]
  change (∑ j : Fin n, P i j *
      (stayExp 1 (d₀ i) + expFactor 1 (d₀ i) * W (cyclicSit n j))) = _
  have hrewrite : ∑ j : Fin n, P i j * (stayExp 1 (d₀ i) +
      expFactor 1 (d₀ i) * W (cyclicSit n j)) =
      (∑ j, P i j) * stayExp 1 (d₀ i) +
        expFactor 1 (d₀ i) * ∑ j, P i j * W (cyclicSit n j) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hrewrite, hsum, one_mul]

end FiniteModelLemmas

end SafeAgents.OpenHier.WeightedCyclicCoupling

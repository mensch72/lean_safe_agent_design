import Trial.Rules.EndlessWeightedCyclicCoupling
import Trial.Rules.EndlessWeightedBranchingOrderSharpness
import Trial.Rules.EndlessFixedPointInversion

/-!
# Order and conservation laws for weighted cyclic rooms

The weighted cyclic scalar update is the weighted branching update with zero
terminal weight. This module records that identification once, then specializes
the generic order theorems to duration data. It also proves convexity bounds
and the conservation law for doubly stochastic successor matrices.
-/

namespace SafeAgents.OpenHier.WeightedCyclicOrder

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.FixedPointInversion
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedCyclicCoupling

/-! ### The duration-based cyclic update as a branching update -/

/-- The simultaneous weighted cyclic update. The last real parameter is the
scale of the invariant box; there is no terminal edge in a cyclic room. -/
noncomputable def weightedCyclicBranchMap {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  branchMap φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v w

/-- Room-local fixed points of the duration-based weighted cyclic update. -/
noncomputable def WeightedCyclicFixed {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (v : ℝ) (w : Fin n → ℝ) : Prop :=
  BranchFixed φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v w

/-- Fixed points restricted to the common invariant box. -/
noncomputable def weightedCyclicFixedPoints {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (v : ℝ) : Set (Fin n → ℝ) :=
  weightedFixedPoints φ (fun i => expFactor 1 (d₀ i)) (fun i => expFactor 1 (d₁ i))
    (fun i => expFactor 1 (d₂ i)) P (fun _ => 0) v

theorem weightedCyclicBranchMap_apply {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (v : ℝ)
    (w : Fin n → ℝ) (i : Fin n) :
    weightedCyclicBranchMap φ d₁ d₂ d₀ P v w i =
      selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) := by
  simp [weightedCyclicBranchMap, branchMap, outside, weightedOutside]

theorem isFixedPt_weightedCyclicBranchMap_iff {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    IsFixedPt (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) w ↔
      WeightedCyclicFixed φ d₁ d₂ d₀ P v w := by
  unfold weightedCyclicBranchMap WeightedCyclicFixed
  exact isFixedPt_branchMap_iff

theorem weightedCyclicFixed_iff {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ} :
    WeightedCyclicFixed φ d₁ d₂ d₀ P v w ↔
      ∀ i, selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
        (expFactor 1 (d₂ i)) (weightedOutside P w i) (w i) = w i := by
  unfold WeightedCyclicFixed BranchFixed outside weightedOutside
  simp

/-! ### Stochastic rows and convexity -/

theorem weightedStochastic_iff_stochasticWeights_zero {n : ℕ}
    {P : Fin n → Fin n → ℝ} :
    WeightedStochastic P ↔ StochasticWeights P (fun _ : Fin n => (0 : ℝ)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro i
      exact le_rfl
    · intro i
      simpa using h.2 i
  · intro h
    refine ⟨h.1, ?_⟩
    intro i
    simpa using h.2.2 i

/-- A stochastic successor matrix also has stochastic columns. -/
def WeightedDoublyStochastic {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  WeightedStochastic P ∧ ∀ j, ∑ i, P i j = 1

/-- The expected successor value is a convex combination of the room values. -/
theorem weightedOutside_mem_Icc_of_weightedStochastic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedStochastic P) {a b : ℝ}
    {w : Fin n → ℝ} (hw : ∀ j, w j ∈ Icc a b) (i : Fin n) :
    weightedOutside P w i ∈ Icc a b := by
  constructor
  · have hrow : a = ∑ j, P i j * a := by
      rw [← Finset.sum_mul, hP.2 i, one_mul]
    rw [hrow]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hw j).1 (hP.1 i j)
  · have hrow : b = ∑ j, P i j * b := by
      rw [← Finset.sum_mul, hP.2 i, one_mul]
    rw [hrow]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hw j).2 (hP.1 i j)

/-- Nonnegative successor weights make the expected successor value monotone. -/
theorem weightedOutside_mono {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {w w' : Fin n → ℝ} (hww' : w ≤ w') (i : Fin n) :
    weightedOutside P w i ≤ weightedOutside P w' i := by
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hww' j) (hP i j)

/-- Increasing successor weights increases the expected value of a nonnegative
vector. No row-sum hypothesis is needed for this comparison. -/
theorem weightedOutside_mono_weights {n : ℕ} {P Q : Fin n → Fin n → ℝ}
    (hPQ : ∀ i j, P i j ≤ Q i j) {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) : weightedOutside P w i ≤ weightedOutside Q w i := by
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hPQ i j) (hw j)

theorem weightedOutside_one {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (i : Fin n) :
    weightedOutside P (fun _ => (1 : ℝ)) i = 1 := by
  simpa [weightedOutside] using hP.2 i

/-- Doubly stochastic successor matrices preserve the unweighted total. -/
theorem sum_weightedOutside_of_doublyStochastic {n : ℕ}
    {P : Fin n → Fin n → ℝ} (hP : WeightedDoublyStochastic P) (w : Fin n → ℝ) :
    ∑ i, weightedOutside P w i = ∑ j, w j := by
  calc
    ∑ i, weightedOutside P w i = ∑ i, ∑ j, P i j * w j := rfl
    _ = ∑ j, ∑ i, P i j * w j := Finset.sum_comm
    _ = ∑ j, (∑ i, P i j) * w j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = ∑ j, w j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hP.2 j, one_mul]

/-! ### The canonical unit solution and invariant-box bounds -/

theorem weightedCyclicFixed_one {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (v : ℝ) :
    WeightedCyclicFixed φ d₁ d₂ d₀ P v (fun _ => (1 : ℝ)) := by
  rw [weightedCyclicFixed_iff]
  intro i
  rw [weightedOutside_one hP i]
  exact selfRoomMap_v_eq_one φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
    (expFactor 1 (d₂ i)) 1

theorem one_mem_weightedCyclicFixedPoints {n : ℕ} (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP : WeightedStochastic P) (v : ℝ) :
    (fun _ : Fin n => (1 : ℝ)) ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v := by
  exact ⟨one_mem_branchBox v, weightedCyclicFixed_one φ d₁ d₂ d₀ hP v⟩

theorem mem_branchBox_of_mem_weightedCyclicFixedPoints {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {v : ℝ} {w : Fin n → ℝ}
    (hw : w ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) :
    w ∈ branchBox (ι := Fin n) v :=
  hw.1

/-- Every boxed weighted cyclic solution satisfies the explicit two-sided
bounds `min 1 v ≤ w i ≤ max 1 v`. -/
theorem weightedCyclicFixed_bounds {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ}
    (hw : w ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) (i : Fin n) :
    w i ∈ Icc (min 1 v) (max 1 v) :=
  (mem_branchBox.1 (mem_branchBox_of_mem_weightedCyclicFixedPoints hw)) i

theorem weightedCyclicBranchMap_mem_branchBox {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {v : ℝ} (hv : 0 < v)
    {w : Fin n → ℝ} (hw : w ∈ branchBox (ι := Fin n) v) :
    weightedCyclicBranchMap φ d₁ d₂ d₀ P v w ∈ branchBox (ι := Fin n) v := by
  unfold weightedCyclicBranchMap
  exact branchMap_mem_branchBox hφ
    (fun i => SafeAgents.expFactor_pos 1 (d₀ i))
    (fun i => expFactor_one_le_one (hd₀ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₁ i))
    (fun i => expFactor_one_le_one (hd₁ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₂ i))
    (fun i => expFactor_one_le_one (hd₂ i))
    (weightedStochastic_iff_stochasticWeights_zero.1 hP) hv hw

/-! ### Order specializations -/

theorem weightedCyclicBranchMap_monotoneOn_of_staying_eq {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ}
    (hP : WeightedStochastic P) (hd₁ : ∀ i, 0 ≤ d₁ i)
    (h12 : ∀ i, d₁ i = d₂ i) :
    MonotoneOn (weightedCyclicBranchMap φ d₁ d₂ d₀ P v)
      (branchBox (ι := Fin n) v) := by
  unfold weightedCyclicBranchMap
  exact branchMap_monotoneOn_of_staying_eq hP.1
    (fun i => (SafeAgents.expFactor_pos 1 (d₀ i)).le)
    (fun i => expFactor_one_le_one (hd₁ i))
    (fun i => by rw [h12 i])

/-- Equal staying durations give least and greatest boxed solutions, without
any strict-contraction assumption. -/
theorem exists_isLeast_isGreatest_weightedCyclicFixedPoints_of_staying_eq
    {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {v : ℝ} (hv : 0 < v)
    (h12 : ∀ i, d₁ i = d₂ i) :
    ∃ lo hi : Fin n → ℝ,
      IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) lo ∧
      IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) hi := by
  unfold weightedCyclicFixedPoints
  exact exists_isLeast_isGreatest_weightedFixedPoints_of_staying_eq hφ
    (fun i => SafeAgents.expFactor_pos 1 (d₀ i))
    (fun i => expFactor_one_le_one (hd₀ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₁ i))
    (fun i => expFactor_one_le_one (hd₁ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₂ i))
    (fun i => expFactor_one_le_one (hd₂ i))
    (weightedStochastic_iff_stochasticWeights_zero.1 hP) hv
    (fun i => by rw [h12 i])

/-- Longer duration means smaller unit-rate exponential discount. -/
theorem expFactor_one_le_expFactor_one_of_le {a b : ℝ} (h : a ≤ b) :
    expFactor 1 b ≤ expFactor 1 a := by
  unfold SafeAgents.expFactor
  exact Real.exp_le_exp.mpr (by linarith)

theorem weightedCyclicBranchMap_monotoneOn_of_antitone {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hanti : Antitone φ)
    (hP : WeightedStochastic P) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (h12 : ∀ i, d₁ i ≤ d₂ i) {v : ℝ} (hv0 : 0 < v) (hv : 1 ≤ v) :
    MonotoneOn (weightedCyclicBranchMap φ d₁ d₂ d₀ P v)
      (branchBox (ι := Fin n) v) := by
  unfold weightedCyclicBranchMap
  exact branchMap_monotoneOn_of_antitone hφ hanti
    (weightedStochastic_iff_stochasticWeights_zero.1 hP)
    (fun i => (SafeAgents.expFactor_pos 1 (d₀ i)).le)
    (fun i => expFactor_one_le_one (hd₁ i))
    (fun i => expFactor_one_le_one (hd₂ i))
    (fun i => expFactor_one_le_expFactor_one_of_le (h12 i)) hv0 hv

/-- In the positive-feedback regime, an antitone level law yields least and
greatest boxed weighted cyclic solutions, including at unit Lipschitz constant. -/
theorem exists_isLeast_isGreatest_weightedCyclicFixedPoints_of_antitone
    {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hanti : Antitone φ)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hP : WeightedStochastic P) {v : ℝ} (hv0 : 0 < v) (hv : 1 ≤ v)
    (h12 : ∀ i, d₁ i ≤ d₂ i) :
    ∃ lo hi : Fin n → ℝ,
      IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) lo ∧
      IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) hi := by
  unfold weightedCyclicFixedPoints
  exact exists_isLeast_isGreatest_weightedFixedPoints_of_antitone hφ hanti
    (fun i => SafeAgents.expFactor_pos 1 (d₀ i))
    (fun i => expFactor_one_le_one (hd₀ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₁ i))
    (fun i => expFactor_one_le_one (hd₁ i))
    (fun i => SafeAgents.expFactor_pos 1 (d₂ i))
    (fun i => expFactor_one_le_one (hd₂ i))
    (weightedStochastic_iff_stochasticWeights_zero.1 hP) hv0 hv
    (fun i => expFactor_one_le_expFactor_one_of_le (h12 i))

/-! ### Comparisons in successor weights and durations -/

/-- Above the unit value, increasing successor weights increases the full room
update, not just its expected successor value. -/
theorem weightedCyclicBranchMap_mono_weights_of_one_le {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    {v : ℝ} {w : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hPQ : ∀ i j, P i j ≤ Q i j) (hw : ∀ j, 0 ≤ w j)
    (hout : ∀ i, 1 ≤ weightedOutside P w i) (i : Fin n) :
    weightedCyclicBranchMap φ d₁ d₂ d₀ P v w i ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ Q v w i := by
  simp only [weightedCyclicBranchMap_apply]
  exact selfRoomMap_mono_of_one_le hφ (SafeAgents.expFactor_pos 1 (d₀ i)).le
    (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    (hout i) (weightedOutside_mono_weights hPQ hw i) le_rfl

/-- Above the unit value, lengthening the leaving duration decreases the full
room update. -/
theorem weightedCyclicBranchMap_antitone_leavingDuration_of_one_le {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ d₀' : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {v : ℝ} {w : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (h₀ : ∀ i, d₀ i ≤ d₀' i) (hout : ∀ i, 1 ≤ weightedOutside P w i)
    (i : Fin n) :
    weightedCyclicBranchMap φ d₁ d₂ d₀' P v w i ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v w i := by
  simp only [weightedCyclicBranchMap_apply]
  have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) (w i) ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
      (expFactor_one_le_one (hd₂ i))
  unfold selfRoomMap roomValueMap
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (two_sub_pos hdisc).le
  exact mul_le_mul_of_nonneg_right
    (expFactor_one_le_expFactor_one_of_le (h₀ i)) (sub_nonneg.2 (hout i))

/-- Above the unit value, simultaneously lengthening both staying durations
decreases the full room update for every probability-valued reading law. -/
theorem weightedCyclicBranchMap_antitone_stayingDurations_of_one_le {n : ℕ}
    {φ : ℝ → ℝ} {d₁ d₂ d₁' d₂' d₀ : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {v : ℝ} {w : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (h₁ : ∀ i, d₁ i ≤ d₁' i) (h₂ : ∀ i, d₂ i ≤ d₂' i)
    (hout : ∀ i, 1 ≤ weightedOutside P w i) (i : Fin n) :
    weightedCyclicBranchMap φ d₁' d₂' d₀ P v w i ≤
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v w i := by
  simp only [weightedCyclicBranchMap_apply]
  have hdisc : levelDiscount φ (expFactor 1 (d₁' i)) (expFactor 1 (d₂' i)) (w i) ≤
      levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) (w i) := by
    unfold levelDiscount mixedDiscount
    exact add_le_add
      (mul_le_mul_of_nonneg_left (expFactor_one_le_expFactor_one_of_le (h₁ i)) (hφ _).1)
      (mul_le_mul_of_nonneg_left (expFactor_one_le_expFactor_one_of_le (h₂ i))
        (sub_nonneg.2 (hφ _).2))
  unfold selfRoomMap
  exact roomValueMap_mono_discount_of_one_le (SafeAgents.expFactor_pos 1 (d₀ i)).le
    (hout i)
    (levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i))
      (expFactor_one_le_one (hd₂ i))) hdisc

end SafeAgents.OpenHier.WeightedCyclicOrder

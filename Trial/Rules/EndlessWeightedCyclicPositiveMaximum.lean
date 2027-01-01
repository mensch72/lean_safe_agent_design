import Trial.Rules.EndlessWeightedCyclicTheory
import Trial.Rules.EndlessWeightedCyclicRotation

/-!
# A positive-matrix maximum principle for weighted cyclic rooms

Strictly positive stochastic successor rows satisfy a harmonic maximum
principle.  For affine room maps of slope one this characterizes the fixed
points as exactly the constant vectors.  The result needs no invariant box or
sup-norm contraction; in particular it applies at the boundary where the
usual contraction constant is one.
-/

namespace SafeAgents.OpenHier.WeightedCyclicPositiveMaximum

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicRotation

/-- A harmonic vector for a strictly positive finite stochastic matrix is
constant.  The proof evaluates the harmonic equation at a maximizing
coordinate: any strictly smaller coordinate would make the weighted average
strictly smaller than the maximum. -/
theorem exists_eq_const_of_harmonic_of_strictlyPositive
    {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → ι → ℝ} {w : ι → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j, P i j = 1)
    (hpos : ∀ i j, 0 < P i j)
    (hw : ∀ i, (∑ j, P i j * w j) = w i) :
    ∃ c : ℝ, w = fun _ => c := by
  obtain ⟨i, hi⟩ := Finite.exists_max w
  refine ⟨w i, funext fun j => ?_⟩
  by_contra hji
  have hlt : w j < w i := lt_of_le_of_ne (hi j) hji
  have havg : (∑ k, P i k * w k) < w i := by
    calc
      (∑ k, P i k * w k) < ∑ k, P i k * w i := by
        apply Finset.sum_lt_sum
        · intro k _hk
          exact mul_le_mul_of_nonneg_left (hi k) (hP0 i k)
        · exact ⟨j, Finset.mem_univ j,
            mul_lt_mul_of_pos_left hlt (hpos i j)⟩
      _ = w i := by rw [← Finset.sum_mul, hsum i, one_mul]
  rw [hw i] at havg
  exact lt_irrefl _ havg

/-- For successor-only stochastic rows and an affine room map of slope one,
strict positivity of every successor weight characterizes fixed points as
exactly the constant vectors.  Both directions are valid without a box,
positivity of `w`, or a contraction hypothesis. -/
theorem branchFixed_affine_slope_one_iff_exists_const_of_strictlyPositive
    {ι : Type*} [Fintype ι] [Nonempty ι] {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {v : ℝ} {w : ι → ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ (fun _ => 1))
    (hP : StochasticWeights P (fun _ => 0))
    (hpos : ∀ i j, 0 < P i j) :
    BranchFixed φ e₀ e₁ e₂ P (fun _ => 0) v w ↔
      ∃ c : ℝ, w = fun _ => c := by
  have hsum : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have hi := hP.2.2 i
    simpa using hi
  constructor
  · intro hfix
    refine exists_eq_const_of_harmonic_of_strictlyPositive hP.1 hsum hpos ?_
    intro i
    have hi := hfix i
    rw [hAff i] at hi
    simp only [outside, zero_mul, add_zero, one_mul] at hi
    linarith
  · rintro ⟨c, rfl⟩ i
    rw [hAff i]
    simp only [outside, zero_mul, add_zero, one_mul]
    rw [← Finset.sum_mul, hsum i, one_mul]
    ring

/-- The duration-based weighted cyclic fixed-point equations have exactly the
constant solutions at affine slope one when all successor weights are strictly
positive. -/
theorem weightedCyclicFixedPoints_affine_slope_one_iff_exists_const_of_strictlyPositive
    {n : ℕ} [NeZero n] {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) (fun _ => 1))
    (hP : WeightedStochastic P) (hpos : ∀ i j, 0 < P i j) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      ∃ c : ℝ, w = fun _ => c := by
  rw [weightedCyclicFixedPoints_iff_branchFixed (v := 0)]
  exact branchFixed_affine_slope_one_iff_exists_const_of_strictlyPositive
    hAff (stochasticWeights_zero_of_weightedStochastic hP) hpos

/-- At zero durations the room-local weighted cyclic map is just the expected
successor value. -/
theorem weightedCyclicRoomMap_zero_durations {n : ℕ} (φ : ℝ → ℝ)
    (i : Fin n) (outside own : ℝ) :
    weightedCyclicRoomMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) i
      outside own = outside := by
  simpa [weightedCyclicRoomMap, SafeAgents.expFactor] using
    (selfRoomMap_unit_discounts φ outside own)

/-- In the concrete zero-duration cyclic system, strict positivity of the
successor matrix gives the same exact constant-fixed-point characterization. -/
theorem weightedCyclicFixedPoints_zero_durations_iff_exists_const_of_strictlyPositive
    {n : ℕ} [NeZero n] (φ : ℝ → ℝ) {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hP : WeightedStochastic P) (hpos : ∀ i j, 0 < P i j) :
    WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) P w ↔
      ∃ c : ℝ, w = fun _ => c := by
  constructor
  · intro hfix
    refine exists_eq_const_of_harmonic_of_strictlyPositive
      (ι := Fin n) hP.1 hP.2 hpos ?_
    intro i
    have hi := hfix i
    rw [weightedCyclicRoomMap_zero_durations] at hi
    exact hi
  · rintro ⟨c, rfl⟩ i
    rw [weightedCyclicRoomMap_zero_durations]
    unfold weightedOutside
    rw [← Finset.sum_mul, hP.2 i, one_mul]

/-- Strict positivity cannot be dropped from the preceding characterization:
for identity successor weights, every vector is fixed at zero durations. -/
theorem weightedCyclicFixedPoints_zero_durations_identity {n : ℕ} (φ : ℝ → ℝ)
    (w : Fin n → ℝ) :
    WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun i j => if i = j then 1 else 0) w := by
  classical
  intro i
  rw [weightedCyclicRoomMap_zero_durations]
  simp [weightedOutside]

/-- An explicit two-room nonconstant fixed point for identity successor
weights, showing that the constant-family conclusion fails without strict
positivity. -/
theorem weightedCyclicFixedPoints_zero_durations_identity_nonconstant (φ : ℝ → ℝ) :
    ∃ w : Fin 2 → ℝ,
      WeightedCyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun i j => if i = j then 1 else 0) w ∧
      ¬ ∃ c : ℝ, w = fun _ => c := by
  classical
  refine ⟨fun i : Fin 2 => (i.val : ℝ),
    weightedCyclicFixedPoints_zero_durations_identity φ _, ?_⟩
  rintro ⟨c, hc⟩
  have h₀ := congrFun hc 0
  have h₁ := congrFun hc 1
  norm_num at h₀ h₁
  linarith

end SafeAgents.OpenHier.WeightedCyclicPositiveMaximum

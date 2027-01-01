import Trial.Rules.EndlessWeightedCyclicFixedLattice
import Trial.Rules.EndlessWeightedCyclicTheory
import Trial.Rules.EndlessWeightedCyclicStructured
import Mathlib

/-!
# Monotone bottom and top iteration for weighted cyclic rooms

The Knaster--Tarski development constructs extremal fixed points, but does not
compute them by iteration.  This file proves that the lower iterates from the
bottom of a branching box increase, the upper iterates from the top decrease,
and every fixed point lies between the two sequences.  A convergent lower (or
upper) iterate to a fixed point is therefore automatically least (or greatest).
The final section computes these iterates exactly in a one-room example with
discount `1 / 2` and slope `1 / 3`.
-/

namespace SafeAgents.OpenHier.WeightedCyclicMonotoneIteration

open Set Function Filter Topology
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingOrderSharpness
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOrder
open SafeAgents.OpenHier.WeightedCyclicFixedLattice
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicStructured
open SafeAgents.OpenHier.GeneralChainLadder

/-! ### The two endpoints of a branching box -/

/-- The constant vector at the lower endpoint of the invariant box. -/
noncomputable def branchBottom {ι : Type*} (v : ℝ) : ι → ℝ :=
  fun _ => min 1 v

/-- The constant vector at the upper endpoint of the invariant box. -/
noncomputable def branchTop {ι : Type*} (v : ℝ) : ι → ℝ :=
  fun _ => max 1 v

theorem branchBottom_mem_branchBox {ι : Type*} (v : ℝ) :
    branchBottom (ι := ι) v ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact ⟨le_rfl, min_le_max⟩

theorem branchTop_mem_branchBox {ι : Type*} (v : ℝ) :
    branchTop (ι := ι) v ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact ⟨min_le_max, le_rfl⟩

theorem branchBottom_le {ι : Type*} {v : ℝ} {w : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) : branchBottom v ≤ w := by
  intro i
  exact (mem_branchBox.1 hw i).1

theorem le_branchTop {ι : Type*} {v : ℝ} {w : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) : w ≤ branchTop v := by
  intro i
  exact (mem_branchBox.1 hw i).2

theorem branchBottom_le_branchTop {ι : Type*} (v : ℝ) :
    branchBottom (ι := ι) v ≤ branchTop v := by
  intro i
  exact min_le_max

/-! ### One-sided comparison of iterates -/

/-- The ordinary Picard iterates, written recursively so that the order
inductions below do not depend on the orientation of `Function.iterate` lemmas. -/
noncomputable def boxIterate {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x
  | k + 1 => f (boxIterate f x k)

@[simp] theorem boxIterate_zero {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    boxIterate f x 0 = x := rfl

@[simp] theorem boxIterate_succ {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (k : ℕ) : boxIterate f x (k + 1) = f (boxIterate f x k) := rfl

theorem boxIterate_eq_iterate {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) (k : ℕ) : boxIterate f x k = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg f ih

theorem boxIterate_eq_iterate_fun {ι : Type*} (f : (ι → ℝ) → (ι → ℝ))
    (x : ι → ℝ) : boxIterate f x = fun k => f^[k] x := by
  funext k
  exact boxIterate_eq_iterate f x k

theorem boxIterate_mem_branchBox {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    {x : ι → ℝ} (hx : x ∈ branchBox (ι := ι) v) (k : ℕ) :
    boxIterate f x k ∈ branchBox (ι := ι) v := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hmaps ih

/-- Iteration from a subsolution is monotone, as long as the map is monotone
on an invariant box containing the orbit. -/
theorem monotone_boxIterate_of_le_map {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {x : ι → ℝ} (hx : x ∈ branchBox (ι := ι) v) (hxf : x ≤ f x) :
    Monotone (boxIterate f x) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact hxf
  | succ k ih =>
      change f (boxIterate f x k) ≤ f (boxIterate f x (k + 1))
      exact hmono (boxIterate_mem_branchBox hmaps hx k)
        (boxIterate_mem_branchBox hmaps hx (k + 1)) ih

/-- Iteration from a supersolution is antitone. -/
theorem antitone_boxIterate_of_map_le {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {x : ι → ℝ} (hx : x ∈ branchBox (ι := ι) v) (hfx : f x ≤ x) :
    Antitone (boxIterate f x) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => exact hfx
  | succ k ih =>
      change f (boxIterate f x (k + 1)) ≤ f (boxIterate f x k)
      exact hmono (boxIterate_mem_branchBox hmaps hx (k + 1))
        (boxIterate_mem_branchBox hmaps hx k) ih

/-- A supersolution is an upper bound for every iterate started below it. -/
theorem boxIterate_le_of_map_le {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {x y : ι → ℝ} (hx : x ∈ branchBox (ι := ι) v)
    (hy : y ∈ branchBox (ι := ι) v) (hxy : x ≤ y) (hyf : f y ≤ y) (k : ℕ) :
    boxIterate f x k ≤ y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
      change f (boxIterate f x k) ≤ y
      calc
        f (boxIterate f x k) ≤ f y :=
          hmono (boxIterate_mem_branchBox hmaps hx k) hy ih
        _ ≤ y := hyf

/-- A subsolution is a lower bound for every iterate started above it. -/
theorem le_boxIterate_of_le_map {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {x y : ι → ℝ} (hx : x ∈ branchBox (ι := ι) v)
    (hy : y ∈ branchBox (ι := ι) v) (hxy : x ≤ y) (hxf : x ≤ f x) (k : ℕ) :
    x ≤ boxIterate f y k := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
      change x ≤ f (boxIterate f y k)
      calc
        x ≤ f x := hxf
        _ ≤ f (boxIterate f y k) :=
          hmono hx (boxIterate_mem_branchBox hmaps hy k) ih

/-! ### Bottom/top iteration and the fixed-point sandwich -/

theorem monotone_boxIterate_branchBottom {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v)) :
    Monotone (boxIterate f (branchBottom v)) :=
  monotone_boxIterate_of_le_map hmaps hmono (branchBottom_mem_branchBox v)
    (branchBottom_le (hmaps (branchBottom_mem_branchBox v)))

theorem antitone_boxIterate_branchTop {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v)) :
    Antitone (boxIterate f (branchTop v)) :=
  antitone_boxIterate_of_map_le hmaps hmono (branchTop_mem_branchBox v)
    (le_branchTop (hmaps (branchTop_mem_branchBox v)))

theorem boxIterate_branchBottom_le_fixed {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {z : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v) (hzfix : IsFixedPt f z) (k : ℕ) :
    boxIterate f (branchBottom v) k ≤ z :=
  boxIterate_le_of_map_le hmaps hmono (branchBottom_mem_branchBox v) hz
    (branchBottom_le hz) hzfix.le k

theorem fixed_le_boxIterate_branchTop {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {z : ι → ℝ} (hz : z ∈ branchBox (ι := ι) v) (hzfix : IsFixedPt f z) (k : ℕ) :
    z ≤ boxIterate f (branchTop v) k :=
  le_boxIterate_of_le_map hmaps hmono hz (branchTop_mem_branchBox v)
    (le_branchTop hz) hzfix.ge k

/-- The lower and upper Picard sequences bracket one another at every finite
time, even when the update is not continuous and has many fixed points. -/
theorem boxIterate_branchBottom_le_boxIterate_branchTop
    {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v)) (k : ℕ) :
    boxIterate f (branchBottom v) k ≤ boxIterate f (branchTop v) k := by
  induction k with
  | zero => exact branchBottom_le_branchTop v
  | succ k ih =>
      change f (boxIterate f (branchBottom v) k) ≤
        f (boxIterate f (branchTop v) k)
      exact hmono
        (boxIterate_mem_branchBox hmaps (branchBottom_mem_branchBox v) k)
        (boxIterate_mem_branchBox hmaps (branchTop_mem_branchBox v) k) ih

/-! ### A convergent extremal iterate is extremal among all fixed points -/

theorem isLeast_boxFixed_of_tendsto_boxIterate_branchBottom
    {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {lo : ι → ℝ} (hlo : Tendsto (boxIterate f (branchBottom v)) atTop (𝓝 lo))
    (hfix : IsFixedPt f lo) :
    IsLeast {w | w ∈ branchBox (ι := ι) v ∧ IsFixedPt f w} lo := by
  have hmem : lo ∈ branchBox (ι := ι) v :=
    (branchBox_closed v).mem_of_tendsto hlo <| Eventually.of_forall fun k =>
      boxIterate_mem_branchBox hmaps (branchBottom_mem_branchBox v) k
  refine ⟨⟨hmem, hfix⟩, ?_⟩
  intro z hz
  exact le_of_tendsto' hlo fun k =>
    boxIterate_branchBottom_le_fixed hmaps hmono hz.1 hz.2 k

theorem isGreatest_boxFixed_of_tendsto_boxIterate_branchTop
    {ι : Type*} {v : ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hmaps : MapsTo f (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn f (branchBox (ι := ι) v))
    {hi : ι → ℝ} (hhi : Tendsto (boxIterate f (branchTop v)) atTop (𝓝 hi))
    (hfix : IsFixedPt f hi) :
    IsGreatest {w | w ∈ branchBox (ι := ι) v ∧ IsFixedPt f w} hi := by
  have hmem : hi ∈ branchBox (ι := ι) v :=
    (branchBox_closed v).mem_of_tendsto hhi <| Eventually.of_forall fun k =>
      boxIterate_mem_branchBox hmaps (branchTop_mem_branchBox v) k
  refine ⟨⟨hmem, hfix⟩, ?_⟩
  intro z hz
  exact ge_of_tendsto' hhi fun k =>
    fixed_le_boxIterate_branchTop hmaps hmono hz.1 hz.2 k

/-! ### Specialization to weighted cyclic fixed points -/

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
  {P : Fin n → Fin n → ℝ} {v : ℝ}

theorem weightedCyclic_boxIterate_branchBottom_le
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v)
    {w : Fin n → ℝ} (hw : w ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) (k : ℕ) :
    boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchBottom v) k ≤ w :=
  boxIterate_branchBottom_le_fixed h.mapsTo h.monotoneOn hw.1
    (isFixedPt_weightedCyclicBranchMap_iff.2 hw.2) k

theorem weightedCyclic_le_boxIterate_branchTop
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v)
    {w : Fin n → ℝ} (hw : w ∈ weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) (k : ℕ) :
    w ≤ boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchTop v) k :=
  fixed_le_boxIterate_branchTop h.mapsTo h.monotoneOn hw.1
    (isFixedPt_weightedCyclicBranchMap_iff.2 hw.2) k

theorem isLeast_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchBottom
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v)
    {lo : Fin n → ℝ}
    (hlo : Tendsto
      (boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchBottom v))
      atTop (𝓝 lo))
    (hfix : WeightedCyclicFixed φ d₁ d₂ d₀ P v lo) :
    IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) lo := by
  have H := isLeast_boxFixed_of_tendsto_boxIterate_branchBottom h.mapsTo h.monotoneOn hlo
    (isFixedPt_weightedCyclicBranchMap_iff.2 hfix)
  refine ⟨⟨H.1.1, hfix⟩, ?_⟩
  intro w hw
  exact H.2 ⟨hw.1, isFixedPt_weightedCyclicBranchMap_iff.2 hw.2⟩

theorem isGreatest_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchTop
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v)
    {hi : Fin n → ℝ}
    (hhi : Tendsto
      (boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchTop v))
      atTop (𝓝 hi))
    (hfix : WeightedCyclicFixed φ d₁ d₂ d₀ P v hi) :
    IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) hi := by
  have H := isGreatest_boxFixed_of_tendsto_boxIterate_branchTop h.mapsTo h.monotoneOn hhi
    (isFixedPt_weightedCyclicBranchMap_iff.2 hfix)
  refine ⟨⟨H.1.1, hfix⟩, ?_⟩
  intro w hw
  exact H.2 ⟨hw.1, isFixedPt_weightedCyclicBranchMap_iff.2 hw.2⟩

/-! ### Strict contractions: both endpoint iterations converge to the unit solution -/

theorem weightedCyclicProductMap_eq_weightedCyclicBranchMap :
    weightedCyclicProductMap φ d₁ d₂ d₀ P =
      weightedCyclicBranchMap φ d₁ d₂ d₀ P v := by
  rw [weightedCyclicProductMap_eq_branchMap φ d₁ d₂ d₀ P v]
  rfl

theorem tendsto_weightedCyclic_boxIterate_branchBottom_one_of_contraction
    (hP : WeightedStochastic P) {K : ℝ}
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K) :
    Tendsto (boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchBottom v))
      atTop (𝓝 (fun _ => (1 : ℝ))) := by
  have h := weightedCyclicProductMap_picard_tendsto_one hP hcont
    (branchBottom v) (branchBottom_mem_branchBox v)
  rw [weightedCyclicProductMap_eq_weightedCyclicBranchMap] at h
  rw [boxIterate_eq_iterate_fun]
  exact h

theorem tendsto_weightedCyclic_boxIterate_branchTop_one_of_contraction
    (hP : WeightedStochastic P) {K : ℝ}
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K) :
    Tendsto (boxIterate (weightedCyclicBranchMap φ d₁ d₂ d₀ P v) (branchTop v))
      atTop (𝓝 (fun _ => (1 : ℝ))) := by
  have h := weightedCyclicProductMap_picard_tendsto_one hP hcont
    (branchTop v) (branchTop_mem_branchBox v)
  rw [weightedCyclicProductMap_eq_weightedCyclicBranchMap] at h
  rw [boxIterate_eq_iterate_fun]
  exact h

theorem isLeast_isGreatest_weightedCyclicFixedPoints_one_of_contraction
    (h : WeightedCyclicMonotoneMap φ d₁ d₂ d₀ P v)
    (hP : WeightedStochastic P) {K : ℝ}
    (hcont : WeightedCyclicContraction φ d₁ d₂ d₀ P v K) :
    IsLeast (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) (fun _ => (1 : ℝ)) ∧
      IsGreatest (weightedCyclicFixedPoints φ d₁ d₂ d₀ P v) (fun _ => (1 : ℝ)) := by
  have hfix : WeightedCyclicFixed φ d₁ d₂ d₀ P v (fun _ => (1 : ℝ)) :=
    weightedCyclicFixed_one φ d₁ d₂ d₀ hP v
  constructor
  · exact isLeast_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchBottom h
      (tendsto_weightedCyclic_boxIterate_branchBottom_one_of_contraction hP hcont) hfix
  · exact isGreatest_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchTop h
      (tendsto_weightedCyclic_boxIterate_branchTop_one_of_contraction hP hcont) hfix

/-! ### An exact one-room computation -/

/-- The unique successor row in a one-room cycle. -/
noncomputable def oneRoomP : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

/-- Duration `log 2`, whose unit-rate exponential discount is `1 / 2`. -/
noncomputable def oneRoomDuration : Fin 1 → ℝ := fun _ => Real.log 2

/-- A constant probability-valued reading law for the monotone-map hypothesis. -/
noncomputable def constantHalfΦ : ℝ → ℝ := fun _ => 1 / 2

/-- The one-room weighted cyclic update on the box `[1,2]`. -/
noncomputable abbrev oneRoomUpdate (φ : ℝ → ℝ) (w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  weightedCyclicBranchMap φ oneRoomDuration oneRoomDuration oneRoomDuration oneRoomP 2 w

theorem oneRoomP_weightedStochastic : WeightedStochastic oneRoomP := by
  constructor
  · intro i j
    norm_num [oneRoomP]
  · intro i
    simp [oneRoomP]

theorem oneRoom_expFactor_log_two : expFactor 1 (Real.log 2) = 1 / 2 := by
  unfold SafeAgents.expFactor
  norm_num only [one_mul]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Equal discounts cancel the reading law.  With discount `1 / 2`, the affine
slope is `(1/2) / (2 - 1/2) = 1/3`. -/
theorem oneRoomUpdate_apply (φ : ℝ → ℝ) (w : Fin 1 → ℝ) (i : Fin 1) :
    oneRoomUpdate φ w i = 1 + (1 / 3 : ℝ) * (w i - 1) := by
  change weightedCyclicBranchMap φ oneRoomDuration oneRoomDuration oneRoomDuration
    oneRoomP 2 w i = _
  rw [weightedCyclicBranchMap_apply]
  have hexp : expFactor 1 (oneRoomDuration i) = 1 / 2 := by
    simpa only [oneRoomDuration] using oneRoom_expFactor_log_two
  have hout : weightedOutside oneRoomP w i = w i := by
    fin_cases i
    simp [weightedOutside, oneRoomP]
  rw [hexp, hout, selfRoomMap_all_equalDiscounts]
  norm_num [ladderSlope]

/-- The lower endpoint is already the unit fixed point in this example. -/
theorem boxIterate_oneRoomUpdate_branchBottom (φ : ℝ → ℝ) (k : ℕ) :
    boxIterate (oneRoomUpdate φ) (branchBottom 2) k = fun _ => (1 : ℝ) := by
  induction k with
  | zero =>
      funext i
      norm_num [branchBottom]
  | succ k ih =>
      rw [boxIterate_succ, ih]
      funext i
      change oneRoomUpdate φ (fun _ : Fin 1 => (1 : ℝ)) i = 1
      rw [oneRoomUpdate_apply]
      norm_num

/-- Starting at the upper endpoint `2`, the exact value after `k` steps is
`1 + (1/3)^k`. -/
theorem boxIterate_oneRoomUpdate_branchTop (φ : ℝ → ℝ) (k : ℕ) :
    boxIterate (oneRoomUpdate φ) (branchTop 2) k =
      fun _ => 1 + (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero =>
      funext i
      norm_num [branchTop]
  | succ k ih =>
      rw [boxIterate_succ, ih]
      funext i
      change oneRoomUpdate φ (fun _ : Fin 1 => 1 + (1 / 3 : ℝ) ^ k) i = _
      rw [oneRoomUpdate_apply, pow_succ]
      ring

theorem boxIterate_oneRoomUpdate_branchBottom_fun (φ : ℝ → ℝ) :
    boxIterate (oneRoomUpdate φ) (branchBottom 2) =
      fun _ : ℕ => fun _ : Fin 1 => (1 : ℝ) := by
  funext k
  exact boxIterate_oneRoomUpdate_branchBottom φ k

theorem boxIterate_oneRoomUpdate_branchTop_fun (φ : ℝ → ℝ) :
    boxIterate (oneRoomUpdate φ) (branchTop 2) =
      fun k : ℕ => fun _ : Fin 1 => 1 + (1 / 3 : ℝ) ^ k := by
  funext k
  exact boxIterate_oneRoomUpdate_branchTop φ k

/-- The first three upper iterates have the explicit values `2`, `4/3`, `10/9`. -/
theorem oneRoomUpdate_iterate_explicit_numbers (φ : ℝ → ℝ) :
    boxIterate (oneRoomUpdate φ) (branchTop 2) 0 0 = 2 ∧
      boxIterate (oneRoomUpdate φ) (branchTop 2) 1 0 = 4 / 3 ∧
      boxIterate (oneRoomUpdate φ) (branchTop 2) 2 0 = 10 / 9 := by
  simp only [boxIterate_oneRoomUpdate_branchTop_fun]
  norm_num

theorem tendsto_boxIterate_oneRoomUpdate_branchBottom (φ : ℝ → ℝ) :
    Tendsto (boxIterate (oneRoomUpdate φ) (branchBottom 2)) atTop
      (𝓝 (fun _ => (1 : ℝ))) := by
  rw [boxIterate_oneRoomUpdate_branchBottom_fun]
  exact tendsto_const_nhds

theorem tendsto_boxIterate_oneRoomUpdate_branchTop (φ : ℝ → ℝ) :
    Tendsto (boxIterate (oneRoomUpdate φ) (branchTop 2)) atTop
      (𝓝 (fun _ => (1 : ℝ))) := by
  rw [boxIterate_oneRoomUpdate_branchTop_fun, tendsto_pi_nhds]
  intro i
  have hpow : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds.add hpow)

/-- The duration data satisfy all hypotheses of the boxed monotone-map API. -/
theorem oneRoomMonotoneMap :
    WeightedCyclicMonotoneMap constantHalfΦ oneRoomDuration oneRoomDuration
      oneRoomDuration oneRoomP 2 := by
  apply weightedCyclicMonotoneMap_of_stayingEq
  · intro x
    norm_num [constantHalfΦ]
  · intro i
    exact Real.log_nonneg (by norm_num)
  · intro i
    exact Real.log_nonneg (by norm_num)
  · intro i
    exact Real.log_nonneg (by norm_num)
  · exact oneRoomP_weightedStochastic
  · norm_num
  · intro i
    rfl

/-- In the explicit example, both endpoint iterations converge to the unique
boxed solution, and the general extremality criteria identify it as least and
greatest. -/
theorem oneRoom_isLeast_isGreatest_unit :
    IsLeast (weightedCyclicFixedPoints constantHalfΦ oneRoomDuration oneRoomDuration
      oneRoomDuration oneRoomP 2) (fun _ => (1 : ℝ)) ∧
    IsGreatest (weightedCyclicFixedPoints constantHalfΦ oneRoomDuration oneRoomDuration
      oneRoomDuration oneRoomP 2) (fun _ => (1 : ℝ)) := by
  have hfix : WeightedCyclicFixed constantHalfΦ oneRoomDuration oneRoomDuration
      oneRoomDuration oneRoomP 2 (fun _ => (1 : ℝ)) :=
    weightedCyclicFixed_one constantHalfΦ oneRoomDuration oneRoomDuration oneRoomDuration
      oneRoomP_weightedStochastic 2
  have hbottom : Tendsto
      (boxIterate (weightedCyclicBranchMap constantHalfΦ oneRoomDuration oneRoomDuration
        oneRoomDuration oneRoomP 2) (branchBottom 2)) atTop (𝓝 (fun _ => (1 : ℝ))) := by
    simpa only [oneRoomUpdate] using
      (tendsto_boxIterate_oneRoomUpdate_branchBottom constantHalfΦ)
  have htop : Tendsto
      (boxIterate (weightedCyclicBranchMap constantHalfΦ oneRoomDuration oneRoomDuration
        oneRoomDuration oneRoomP 2) (branchTop 2)) atTop (𝓝 (fun _ => (1 : ℝ))) := by
    simpa only [oneRoomUpdate] using
      (tendsto_boxIterate_oneRoomUpdate_branchTop constantHalfΦ)
  exact ⟨isLeast_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchBottom
      oneRoomMonotoneMap hbottom hfix,
    isGreatest_weightedCyclicFixedPoints_of_tendsto_boxIterate_branchTop
      oneRoomMonotoneMap htop hfix⟩

end SafeAgents.OpenHier.WeightedCyclicMonotoneIteration

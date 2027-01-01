import Trial.Rules.EndlessWeightedCyclicResolventStability
import Trial.Rules.EndlessWeightedCyclicStructured
import Mathlib

/-!
# Adjoint and time-reversal duality for weighted cyclic affine rooms

For a discounted successor matrix `A`, forward room values solve
`(I - A) w = b`, while backward occupancy vectors solve `ν (I - A) = π`.
The second equation is the discounted harmonic equation for `Aᵀ`.  We prove
the componentwise Bellman forms, the fundamental-matrix transpose formula,
existence and uniqueness of backward occupancy using only `‖A‖ < 1`, and the
pairing identity `ν · b = π · w`.  Directed cycle products reverse under
transpose.  An explicit two-room weighted cycle checks the formulas numerically.
-/

namespace SafeAgents.OpenHier.WeightedCyclicAdjointDuality

open scoped Matrix Matrix.Norms.Operator BigOperators
open SafeAgents OpenHier
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.WeightedCyclicResolventStability
open SafeAgents.OpenHier.WeightedCyclicStructured

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Forward and backward Bellman equations -/

/-- The adjoint, or backward occupancy, equation `ν (I - A) = π`. -/
def AdjointDiscountedHarmonic (A : Matrix ι ι ℝ) (π ν : ι → ℝ) : Prop :=
  ν ᵥ* (1 - A) = π

/-- The backward row equation is exactly the forward column equation for the
transposed matrix. -/
theorem adjointDiscountedHarmonic_iff_transpose {A : Matrix ι ι ℝ} {π ν : ι → ℝ} :
    AdjointDiscountedHarmonic A π ν ↔ DiscountedHarmonic Aᵀ π ν := by
  unfold AdjointDiscountedHarmonic DiscountedHarmonic
  rw [← Matrix.mulVec_transpose]
  have h : (1 - A)ᵀ = 1 - Aᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [h]

/-- Componentwise form of the forward discounted Bellman equation. -/
theorem discountedHarmonic_iff_components {A : Matrix ι ι ℝ} {b w : ι → ℝ} :
    DiscountedHarmonic A b w ↔ ∀ i, w i = b i + ∑ j, A i j * w j := by
  rw [discountedHarmonic_iff_eq_add]
  constructor
  · intro h i
    have hi := congrFun h i
    simpa only [Pi.add_apply, Matrix.mulVec_apply_eq_sum] using hi
  · intro h
    funext i
    simpa only [Pi.add_apply, Matrix.mulVec_apply_eq_sum] using h i

/-- The backward Bellman equation in flow form `ν = π + ν A`. -/
theorem adjointDiscountedHarmonic_iff_eq_add {A : Matrix ι ι ℝ} {π ν : ι → ℝ} :
    AdjointDiscountedHarmonic A π ν ↔ ν = π + ν ᵥ* A := by
  unfold AdjointDiscountedHarmonic
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_iff_eq_add]

/-- Componentwise form of the backward discounted Bellman equation. -/
theorem adjointDiscountedHarmonic_iff_components {A : Matrix ι ι ℝ} {π ν : ι → ℝ} :
    AdjointDiscountedHarmonic A π ν ↔
      ∀ j, ν j = π j + ∑ i, ν i * A i j := by
  rw [adjointDiscountedHarmonic_iff_eq_add]
  constructor
  · intro h j
    have hj := congrFun h j
    simpa only [Pi.add_apply, Matrix.vecMul_apply_eq_sum] using hj
  · intro h
    funext j
    simpa only [Pi.add_apply, Matrix.vecMul_apply_eq_sum] using h j

/-! ### Transpose of the fundamental matrix -/

/-- The Neumann fundamental matrix commutes with transpose, without any
norm or convergence hypothesis (both sides are the same `tsum` when it
converges, and both are zero in the non-summable convention otherwise). -/
theorem fundamentalMatrix_transpose (A : Matrix ι ι ℝ) :
    fundamentalMatrix Aᵀ = (fundamentalMatrix A)ᵀ := by
  unfold fundamentalMatrix
  rw [Matrix.transpose_tsum]
  apply tsum_congr
  intro k
  exact (Matrix.transpose_pow A k).symm

/-- Transposition is an involution on adjoint discounted systems. -/
theorem adjointDiscountedHarmonic_transpose_transpose
    {A : Matrix ι ι ℝ} {π ν : ι → ℝ} :
    AdjointDiscountedHarmonic Aᵀᵀ π ν ↔ AdjointDiscountedHarmonic A π ν := by
  rw [Matrix.transpose_transpose]

/-! ### Backward existence, uniqueness, and the duality pairing -/

/-- The discounted occupation vector solves the backward equation.  Only the
forward operator-norm bound is needed. -/
theorem adjointDiscountedHarmonic_discountedOccupation
    {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) (π : ι → ℝ) :
    AdjointDiscountedHarmonic A π (discountedOccupation A π) :=
  discountedOccupation_vecMul_one_sub hA π

/-- Every backward solution is the discounted occupation vector.  The proof
uses `(I - A) N = I`, so no bound on `‖Aᵀ‖` is required. -/
theorem eq_discountedOccupation_of_adjointDiscountedHarmonic
    {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) {π ν : ι → ℝ}
    (hν : AdjointDiscountedHarmonic A π ν) :
    ν = discountedOccupation A π := by
  unfold AdjointDiscountedHarmonic at hν
  unfold discountedOccupation
  calc
    ν = ν ᵥ* (1 : Matrix ι ι ℝ) := by simp
    _ = ν ᵥ* ((1 - A) * fundamentalMatrix A) := by
      rw [one_sub_mul_fundamentalMatrix hA]
    _ = (ν ᵥ* (1 - A)) ᵥ* fundamentalMatrix A := by
      rw [Matrix.vecMul_vecMul]
    _ = π ᵥ* fundamentalMatrix A := by rw [hν]

/-- Under a forward strict contraction, backward occupancy exists, is unique,
and has the explicit fundamental-matrix formula. -/
theorem adjointDiscountedHarmonic_iff_eq_discountedOccupation
    {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) {π ν : ι → ℝ} :
    AdjointDiscountedHarmonic A π ν ↔ ν = discountedOccupation A π := by
  constructor
  · exact eq_discountedOccupation_of_adjointDiscountedHarmonic hA
  · rintro rfl
    exact adjointDiscountedHarmonic_discountedOccupation hA π

/-- **Adjoint pairing identity.**  If `w` is a forward value with source `b`
and `ν` is a backward occupancy with initial mass `π`, then `ν · b = π · w`.
No contraction hypothesis is needed. -/
theorem dotProduct_source_eq_dotProduct_initial_of_adjoint
    {A : Matrix ι ι ℝ} {b w π ν : ι → ℝ}
    (hw : DiscountedHarmonic A b w) (hν : AdjointDiscountedHarmonic A π ν) :
    ν ⬝ᵥ b = π ⬝ᵥ w := by
  unfold DiscountedHarmonic at hw
  unfold AdjointDiscountedHarmonic at hν
  calc
    ν ⬝ᵥ b = ν ⬝ᵥ ((1 - A) *ᵥ w) := by rw [hw]
    _ = (ν ᵥ* (1 - A)) ⬝ᵥ w := Matrix.dotProduct_mulVec ν (1 - A) w
    _ = π ⬝ᵥ w := by rw [hν]

/-- The same pairing for the explicit fundamental-matrix solutions, again
without any norm hypothesis. -/
theorem discountedOccupation_dotProduct_fundamentalMatrix
    (A : Matrix ι ι ℝ) (π b : ι → ℝ) :
    discountedOccupation A π ⬝ᵥ b = π ⬝ᵥ (fundamentalMatrix A *ᵥ b) :=
  (Matrix.dotProduct_mulVec π (fundamentalMatrix A) b).symm

/-! ### Resolvent and directed-cycle invariants -/

/-- The resolvent determinant is unchanged by time reversal. -/
theorem det_one_sub_transpose (A : Matrix ι ι ℝ) :
    (1 - Aᵀ).det = (1 - A).det := by
  have h : (1 - A)ᵀ = 1 - Aᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [← h, Matrix.det_transpose]

/-- The fundamental-matrix determinant is unchanged by time reversal. -/
theorem det_fundamentalMatrix_transpose (A : Matrix ι ι ℝ) :
    (fundamentalMatrix Aᵀ).det = (fundamentalMatrix A).det := by
  rw [fundamentalMatrix_transpose, Matrix.det_transpose]

/-- The product of successor weights around a directed cycle specified by a
finite permutation. -/
def directedCycleProduct (P : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∏ i, P i (σ i)

omit [DecidableEq ι] in
/-- Transposition reverses the orientation of every directed cycle. -/
theorem directedCycleProduct_transpose (P : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    directedCycleProduct Pᵀ σ = directedCycleProduct P σ.symm := by
  simp only [directedCycleProduct, Matrix.transpose_apply]
  refine Fintype.prod_equiv σ (fun i => P (σ i) i)
    (fun j => P j (σ.symm j)) ?_
  intro i
  rw [Equiv.symm_apply_apply]

/-- For an involutive room permutation, the directed cycle product itself is
invariant under transposition. -/
theorem directedCycleProduct_transpose_of_involutive
    (P : Matrix ι ι ℝ) {σ : Equiv.Perm ι} (hσ : Function.Involutive σ) :
    directedCycleProduct Pᵀ σ = directedCycleProduct P σ := by
  have hs : σ.symm = σ := by
    ext i
    apply σ.injective
    rw [Equiv.apply_symm_apply, hσ i]
  rw [directedCycleProduct_transpose, hs]

/-! ### Bridge to affine weighted cyclic fixed points -/

variable {n : ℕ}

/-- Entries of the time-reversed discounted successor matrix. -/
@[simp] theorem discountedSuccessor_transpose_apply
    (a : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (i j : Fin n) :
    (discountedSuccessor a P)ᵀ i j = a j * P j i := by
  rw [Matrix.transpose_apply, discountedSuccessor_apply]

/-- The backward Bellman equation for a discounted weighted successor room,
written directly in terms of its slopes and successor weights. -/
theorem adjoint_discountedSuccessor_iff_components
    (a : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (π ν : Fin n → ℝ) :
    AdjointDiscountedHarmonic (discountedSuccessor a P) π ν ↔
      ∀ j, ν j = π j + ∑ i, ν i * (a i * P i j) := by
  simp only [adjointDiscountedHarmonic_iff_components, discountedSuccessor_apply]

/-- **Weighted-room duality pairing.**  A forward affine weighted cyclic fixed
point and a backward occupancy have equal source/initial-mass pairings. -/
theorem weightedCyclicFixedPoints_affine_adjoint_pairing
    {φ : ℝ → ℝ} {d₁ d₂ d₀ a : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {w π ν : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a)
    (hw : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w)
    (hν : AdjointDiscountedHarmonic (discountedSuccessor a P) π ν) :
    ν ⬝ᵥ (fun i => 1 - a i) = π ⬝ᵥ w :=
  dotProduct_source_eq_dotProduct_initial_of_adjoint
    ((weightedCyclicFixedPoints_affine_iff_discountedHarmonic hAff).1 hw) hν

/-! ### A concrete two-room weighted cycle -/

/-- Room durations `log 2` and `log 4`, hence discounts `1/2` and `1/4`. -/
noncomputable def dualDuration : Fin 2 → ℝ := ![Real.log 2, Real.log 4]

/-- The discounts induced by `dualDuration`. -/
noncomputable def dualDiscount : Fin 2 → ℝ := fun i => expFactor 1 (dualDuration i)

/-- Equal-discount affine slopes `1/3` and `1/7`. -/
noncomputable def dualSlope : Fin 2 → ℝ := fun i => ladderSlope (dualDiscount i)

/-- The deterministic two-cycle, with genuinely stochastic successor rows. -/
def dualP : Fin 2 → Fin 2 → ℝ := !![0, 1; 1, 0]

/-- An arbitrary constant reading law; equal discounts make it irrelevant. -/
def dualΦ : ℝ → ℝ := fun _ => 1 / 2

/-- The discounted successor matrix `[[0, 1/3], [1/7, 0]]`. -/
def dualA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 3; 1 / 7, 0]

/-- The forward source `1 - dualSlope = (2/3, 6/7)`. -/
def dualSource : Fin 2 → ℝ := ![2 / 3, 6 / 7]

/-- Initial mass for the backward equation. -/
def dualInitial : Fin 2 → ℝ := ![1, 2]

/-- The forward fixed value. -/
def dualValue : Fin 2 → ℝ := ![1, 1]

theorem dualValue_eq_one : dualValue = fun _ => 1 := by
  funext i
  fin_cases i <;> rfl

/-- The explicit backward occupancy `(27/20, 49/20)`. -/
def dualOccupancy : Fin 2 → ℝ := ![27 / 20, 49 / 20]

/-- The room permutation exchanging the two rooms. -/
def dualCycle : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem dualDiscount_eq : dualDiscount = ![1 / 2, 1 / 4] := by
  funext i
  fin_cases i <;>
    norm_num [dualDiscount, dualDuration, SafeAgents.expFactor,
      Real.exp_neg, Real.exp_log]

theorem dualSlope_eq : dualSlope = ![1 / 3, 1 / 7] := by
  unfold dualSlope
  rw [dualDiscount_eq]
  funext i
  fin_cases i <;> norm_num [ladderSlope]

theorem dualP_weightedStochastic : WeightedStochastic dualP := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dualP]
  · intro i
    fin_cases i <;> norm_num [dualP, Fin.sum_univ_two]

/-- Equal discounts in each room give the stated affine room law for every
reading law `φ`. -/
theorem dual_roomMapAffine (φ : ℝ → ℝ) :
    RoomMapAffine φ (fun i => expFactor 1 (dualDuration i))
      (fun i => expFactor 1 (dualDuration i))
      (fun i => expFactor 1 (dualDuration i)) dualSlope := by
  intro i outside own
  exact selfRoomMap_all_equalDiscounts φ

theorem dualSuccessor_eq : discountedSuccessor dualSlope dualP = dualA := by
  rw [dualSlope_eq]
  ext i j
  simp only [discountedSuccessor_apply]
  fin_cases i <;> fin_cases j <;> norm_num [dualP, dualA]

theorem dualSource_eq : (fun i => 1 - dualSlope i) = dualSource := by
  rw [dualSlope_eq]
  funext i
  fin_cases i <;> norm_num [dualSource]

theorem dualSlope_nonneg (i : Fin 2) : 0 ≤ dualSlope i := by
  rw [dualSlope_eq]
  fin_cases i <;> norm_num

theorem dualP_nonneg (i j : Fin 2) : 0 ≤ dualP i j := by
  fin_cases i <;> fin_cases j <;> norm_num [dualP]

theorem dual_rowBound (i : Fin 2) :
    dualSlope i * (∑ j, dualP i j) ≤ 1 / 3 := by
  rw [dualSlope_eq]
  fin_cases i <;> norm_num [dualP, Fin.sum_univ_two]

/-- The forward strict contraction bound; no transpose norm bound is used. -/
theorem dual_norm_lt_one : ‖dualA‖ < 1 := by
  rw [← dualSuccessor_eq]
  exact (norm_discountedSuccessor_le (K := 1 / 3) (by norm_num)
    dualSlope_nonneg dualP_nonneg dual_rowBound).trans_lt (by norm_num)

/-- The all-ones vector is a fixed point of the actual duration-based
weighted cyclic room, not merely of an abstract matrix equation. -/
theorem dual_weightedCyclicFixedPoints :
    WeightedCyclicFixedPoints dualΦ dualDuration dualDuration dualDuration
      dualP dualValue := by
  rw [dualValue_eq_one]
  exact SafeAgents.OpenHier.WeightedCyclicTheory.weightedCyclicFixedPoints_one
    dualΦ dualDuration dualDuration dualDuration dualP_weightedStochastic

theorem dual_forwardHarmonic :
    DiscountedHarmonic dualA dualSource dualValue := by
  rw [← dualSuccessor_eq, ← dualSource_eq]
  exact (weightedCyclicFixedPoints_affine_iff_discountedHarmonic
    (dual_roomMapAffine dualΦ)).1 dual_weightedCyclicFixedPoints

/-- Direct rational verification of the backward Bellman equation. -/
theorem dual_backwardHarmonic :
    AdjointDiscountedHarmonic dualA dualInitial dualOccupancy := by
  rw [adjointDiscountedHarmonic_iff_eq_add]
  funext j
  fin_cases j <;>
    norm_num [dualA, dualInitial, dualOccupancy, Pi.add_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

/-- The explicit forward value is the fundamental-matrix solution. -/
theorem dual_forward_fundamentalMatrix :
    fundamentalMatrix dualA *ᵥ dualSource = dualValue :=
  (eq_fundamentalMatrix_mulVec_of_discountedHarmonic
    dual_norm_lt_one dual_forwardHarmonic).symm

/-- The explicit backward occupancy is the discounted occupation solution. -/
theorem dual_backward_fundamentalMatrix :
    discountedOccupation dualA dualInitial = dualOccupancy :=
  (eq_discountedOccupation_of_adjointDiscountedHarmonic
    dual_norm_lt_one dual_backwardHarmonic).symm

/-- The general duality pairing specializes to this two-room example. -/
theorem dual_pairing :
    dualOccupancy ⬝ᵥ dualSource = dualInitial ⬝ᵥ dualValue :=
  dotProduct_source_eq_dotProduct_initial_of_adjoint
    dual_forwardHarmonic dual_backwardHarmonic

/-- Both sides of the example's duality pairing evaluate to `3`. -/
theorem dual_pairing_eq_three :
    dualOccupancy ⬝ᵥ dualSource = 3 ∧ dualInitial ⬝ᵥ dualValue = 3 := by
  constructor
  · norm_num [dotProduct, dualOccupancy, dualSource, Fin.sum_univ_two]
  · norm_num [dotProduct, dualInitial, dualValue, Fin.sum_univ_two]

/-- The two-room resolvent determinant. -/
theorem dual_det_one_sub : (1 - dualA).det = 20 / 21 := by
  norm_num [Matrix.det_fin_two, dualA]

theorem dualCycle_involutive : Function.Involutive dualCycle := by
  intro i
  simp [dualCycle]

/-- The discounted two-cycle has product `1/21`, invariant under reversal. -/
theorem dual_directedCycleProduct :
    directedCycleProduct dualA dualCycle = 1 / 21 := by
  norm_num [directedCycleProduct, dualA, dualCycle, Equiv.swap_apply_def,
    Fin.prod_univ_two]

theorem dual_directedCycleProduct_transpose :
    directedCycleProduct (dualA)ᵀ dualCycle = 1 / 21 := by
  rw [directedCycleProduct_transpose_of_involutive dualA dualCycle_involutive]
  exact dual_directedCycleProduct

/-- In this example the resolvent determinant is exactly one minus the
discounted directed-cycle product. -/
theorem dual_det_eq_one_sub_directedCycleProduct :
    (1 - dualA).det = 1 - directedCycleProduct dualA dualCycle := by
  rw [dual_det_one_sub, dual_directedCycleProduct]
  norm_num

/-! ### Why the adjoint uses dual variables -/

/-- A row-stochastic two-room matrix whose transpose is not row-stochastic. -/
def naiveP : Fin 2 → Fin 2 → ℝ := !![1 / 2, 1 / 2; 1, 0]

/-- The literally transposed successor weights. -/
def naiveTransposeP : Fin 2 → Fin 2 → ℝ :=
  (show Matrix (Fin 2) (Fin 2) ℝ from naiveP)ᵀ

theorem naiveP_weightedStochastic : WeightedStochastic naiveP := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [naiveP]
  · intro i
    fin_cases i <;> norm_num [naiveP, Fin.sum_univ_two]

/-- The original zero-duration room has the all-ones fixed vector. -/
theorem naiveP_forward_fixed :
    WeightedCyclicFixedPoints dualΦ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      naiveP (fun _ => 1) :=
  SafeAgents.OpenHier.WeightedCyclicTheory.weightedCyclicFixedPoints_one
    dualΦ (fun _ => 0) (fun _ => 0) (fun _ => 0) naiveP_weightedStochastic

/-- The same vector is not fixed after literal transposition: its first
successor expectation is `3/2`, not `1`.  Thus a same-vector fixed-point
bijection is false in general; the correct adjoint variable is occupancy. -/
theorem naiveTransposeP_not_fixed :
    ¬ WeightedCyclicFixedPoints dualΦ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      naiveTransposeP (fun _ => 1) := by
  intro h
  have h0 := h 0
  simp only [weightedCyclicRoomMap, SafeAgents.expFactor_zero,
    SafeAgents.OpenHier.WeightedBranchingOrderSharpness.selfRoomMap_unit_discounts] at h0
  norm_num [weightedOutside, naiveTransposeP, naiveP, Matrix.transpose_apply,
    Fin.sum_univ_two] at h0

end

end SafeAgents.OpenHier.WeightedCyclicAdjointDuality

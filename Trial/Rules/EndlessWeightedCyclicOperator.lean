import Trial.Rules.EndlessWeightedCyclicTheory
import Mathlib

/-!
# Linear-operator semantics of weighted cyclic rooms

This module regards discounted successor weights as a finite matrix.  It proves
the Neumann-series formula for the fundamental matrix, represents discounted
harmonic equations by that matrix, and derives occupation-measure conservation
laws.  In the affine equal-staying-discount case it also identifies weighted
cyclic fixed points with harmonic deviations from the unit vector.
-/

namespace SafeAgents.OpenHier.WeightedCyclicOperator

open Filter Topology Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

/-! ### The fundamental matrix of a finite contraction -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Neumann series `I + A + A² + ...`, whenever it converges. -/
def fundamentalMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' k : ℕ, A ^ k

/-- A strict operator-norm bound makes the Neumann series the inverse of
`I - A`. -/
theorem fundamentalMatrix_eq_inv {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    fundamentalMatrix A = (1 - A)⁻¹ := by
  unfold fundamentalMatrix
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact geom_series_eq_inverse A hA

theorem one_sub_mul_fundamentalMatrix {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    (1 - A) * fundamentalMatrix A = 1 := by
  unfold fundamentalMatrix
  exact mul_neg_geom_series A hA

theorem fundamentalMatrix_mul_one_sub {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    fundamentalMatrix A * (1 - A) = 1 := by
  unfold fundamentalMatrix
  exact geom_series_mul_neg A hA

/-- The resolvent identity in the form used by row occupation measures. -/
theorem fundamentalMatrix_eq_one_add_mul {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) :
    fundamentalMatrix A = 1 + fundamentalMatrix A * A := by
  have h := fundamentalMatrix_mul_one_sub hA
  rw [mul_sub, mul_one] at h
  exact eq_add_of_sub_eq h

/-! ### Discounted harmonic values -/

/-- The equation `(I - A) w = b`, equivalently `w = b + A w`. -/
def DiscountedHarmonic (A : Matrix ι ι ℝ) (b w : ι → ℝ) : Prop :=
  (1 - A) *ᵥ w = b

theorem discountedHarmonic_iff_eq_add {A : Matrix ι ι ℝ} {b w : ι → ℝ} :
    DiscountedHarmonic A b w ↔ w = b + A *ᵥ w := by
  unfold DiscountedHarmonic
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · intro h
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

/-- The fundamental matrix applied to the source vector solves the discounted
harmonic equation. -/
theorem discountedHarmonic_fundamentalMatrix {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (b : ι → ℝ) : DiscountedHarmonic A b (fundamentalMatrix A *ᵥ b) := by
  unfold DiscountedHarmonic
  rw [Matrix.mulVec_mulVec, one_sub_mul_fundamentalMatrix hA, Matrix.one_mulVec]

/-- Under a strict norm bound, every discounted harmonic value is obtained from
the fundamental matrix. -/
theorem eq_fundamentalMatrix_mulVec_of_discountedHarmonic
    {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) {b w : ι → ℝ}
    (hw : DiscountedHarmonic A b w) : w = fundamentalMatrix A *ᵥ b := by
  unfold DiscountedHarmonic at hw
  calc
    w = (1 : Matrix ι ι ℝ) *ᵥ w := by simp
    _ = (fundamentalMatrix A * (1 - A)) *ᵥ w := by
      rw [fundamentalMatrix_mul_one_sub hA]
    _ = fundamentalMatrix A *ᵥ ((1 - A) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec]
    _ = fundamentalMatrix A *ᵥ b := by rw [hw]

theorem discountedHarmonic_iff_eq_fundamentalMatrix
    {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1) {b w : ι → ℝ} :
    DiscountedHarmonic A b w ↔ w = fundamentalMatrix A *ᵥ b := by
  constructor
  · exact eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA
  · rintro rfl
    exact discountedHarmonic_fundamentalMatrix hA b

/-- A strictly contracting homogeneous harmonic equation has only the zero
solution. -/
theorem eq_zero_of_eq_mulVec_of_norm_lt_one {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    {u : ι → ℝ} (hu : u = A *ᵥ u) : u = 0 := by
  have hh : DiscountedHarmonic A 0 u := by
    rw [discountedHarmonic_iff_eq_add]
    simpa using hu
  have h := eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA hh
  simpa using h

/-! ### Occupation measures and killing-mass conservation -/

/-- The discounted row occupation measure started from `π`. -/
def discountedOccupation (A : Matrix ι ι ℝ) (π : ι → ℝ) : ι → ℝ :=
  π ᵥ* fundamentalMatrix A

/-- Occupation satisfies the discounted flow equation
`ν = π + ν A`. -/
theorem discountedOccupation_flow {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (π : ι → ℝ) :
    discountedOccupation A π = π + discountedOccupation A π ᵥ* A := by
  unfold discountedOccupation
  calc
    π ᵥ* fundamentalMatrix A = π ᵥ* (1 + fundamentalMatrix A * A) :=
      congrArg (fun M : Matrix ι ι ℝ => π ᵥ* M) (fundamentalMatrix_eq_one_add_mul hA)
    _ = π + (π ᵥ* fundamentalMatrix A) ᵥ* A := by
      simp only [Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMul]

/-- The equivalent resolvent form of the occupation flow equation. -/
theorem discountedOccupation_vecMul_one_sub {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (π : ι → ℝ) :
    discountedOccupation A π ᵥ* (1 - A) = π := by
  unfold discountedOccupation
  calc
    (π ᵥ* fundamentalMatrix A) ᵥ* (1 - A) =
        π ᵥ* (fundamentalMatrix A * (1 - A)) := by
      rw [Matrix.vecMul_vecMul]
    _ = π ᵥ* (1 : Matrix ι ι ℝ) := by rw [fundamentalMatrix_mul_one_sub hA]
    _ = π := Matrix.vecMul_one π

/-- If `κ` is the row leakage, meaning `A 1 + κ = 1`, then the total leaked
occupation mass equals the initial mass. -/
theorem discountedOccupation_dotProduct_leakage {A : Matrix ι ι ℝ}
    (hA : ‖A‖ < 1) (π κ : ι → ℝ)
    (hkill : A *ᵥ (fun _ : ι => (1 : ℝ)) + κ = fun _ => 1) :
    discountedOccupation A π ⬝ᵥ κ = π ⬝ᵥ (fun _ : ι => (1 : ℝ)) := by
  let ν := discountedOccupation A π
  have hflow : ν ᵥ* (1 - A) = π := by
    exact discountedOccupation_vecMul_one_sub hA π
  have h := congrArg (fun x : ι → ℝ => x ⬝ᵥ (fun _ : ι => (1 : ℝ))) hflow
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_dotProduct,
    ← Matrix.dotProduct_mulVec] at h
  have hkill' : A *ᵥ (fun _ : ι => (1 : ℝ)) = (fun _ : ι => (1 : ℝ)) - κ := by
    funext i
    have hi := congrFun hkill i
    change (A *ᵥ (fun _ : ι => (1 : ℝ))) i + κ i = 1 at hi
    change (A *ᵥ (fun _ : ι => (1 : ℝ))) i = 1 - κ i
    linarith
  rw [hkill', dotProduct_sub] at h
  change ν ⬝ᵥ κ = π ⬝ᵥ (fun _ : ι => (1 : ℝ))
  linarith

/-! ### Weighted cyclic successor matrices -/

variable {n : ℕ}

/-- Row discounts applied to successor weights: `(diag a * P) i j = a i * P i j`. -/
def discountedSuccessor (a : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal a * (show Matrix (Fin n) (Fin n) ℝ from P)

@[simp] theorem discountedSuccessor_apply (a : Fin n → ℝ)
    (P : Fin n → Fin n → ℝ) (i j : Fin n) :
    discountedSuccessor a P i j = a i * P i j := by
  simpa only [discountedSuccessor] using
    (Matrix.diagonal_mul a (show Matrix (Fin n) (Fin n) ℝ from P) i j)

/-- The weighted outside expectation is exactly multiplication by `P`. -/
theorem weightedOutside_eq_mulVec (P : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    weightedOutside P w = P *ᵥ w := by
  rfl

theorem discountedSuccessor_mulVec (a : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) :
    discountedSuccessor a P *ᵥ w = fun i => a i * weightedOutside P w i := by
  funext i
  simp [Matrix.mulVec_apply_eq_sum, weightedOutside, Finset.mul_sum, mul_assoc]

/-- The repository's stochastic-row predicate is Mathlib's row-stochastic
matrix predicate. -/
theorem weightedStochastic_iff_mem_rowStochastic {P : Fin n → Fin n → ℝ} :
    WeightedStochastic P ↔ P ∈ Matrix.rowStochastic ℝ (Fin n) := by
  exact Matrix.mem_rowStochastic_iff_sum.symm

/-- A uniform bound on discounted row sums bounds the `L∞` operator norm. -/
theorem norm_discountedSuccessor_le {a : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i, 0 ≤ a i) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, a i * (∑ j, P i j) ≤ K) :
    ‖discountedSuccessor a P‖ ≤ K := by
  rw [Matrix.linfty_opNorm_def]
  let K' : NNReal := ⟨K, hK⟩
  change _ ≤ (K' : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, K']
  change (∑ j, |discountedSuccessor a P i j|) ≤ K
  calc
    (∑ j, |discountedSuccessor a P i j|) = ∑ j, a i * P i j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [discountedSuccessor_apply,
        abs_of_nonneg (mul_nonneg (ha i) (hP i j))]
    _ = a i * ∑ j, P i j := by rw [Finset.mul_sum]
    _ ≤ K := hrow i

end

end SafeAgents.OpenHier.WeightedCyclicOperator

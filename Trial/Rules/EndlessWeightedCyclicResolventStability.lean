import Trial.Rules.EndlessWeightedCyclicOperator
import Mathlib

/-!
# Resolvent stability of weighted cyclic affine systems

This module adds the second resolvent identity and exact disturbance formulas
for the finite discounted-harmonic systems used by weighted cyclic rooms.  It
also identifies affine, zero-terminal-weight branching fixed points with the
operator module's discounted harmonic equation.  The resulting stability bound
requires a strict norm bound only for the first system.
-/

namespace SafeAgents.OpenHier.WeightedCyclicResolventStability

open Set Function
open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.BranchingDynamics
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicTheory
open SafeAgents.OpenHier.WeightedCyclicOperator
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second resolvent identity for two finite strict contractions. -/
theorem fundamentalMatrix_sub_fundamentalMatrix {A B : Matrix ι ι ℝ}
    (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    fundamentalMatrix A - fundamentalMatrix B =
      fundamentalMatrix A * (A - B) * fundamentalMatrix B := by
  have hleft : fundamentalMatrix A * (1 - B) * fundamentalMatrix B =
      fundamentalMatrix A := by
    rw [mul_assoc, one_sub_mul_fundamentalMatrix hB, mul_one]
  have hright : fundamentalMatrix A * (1 - A) * fundamentalMatrix B =
      fundamentalMatrix B := by
    rw [fundamentalMatrix_mul_one_sub hA, one_mul]
  have hident : (1 - B) - (1 - A) = A - B := by abel
  calc
    fundamentalMatrix A - fundamentalMatrix B =
        fundamentalMatrix A * (1 - B) * fundamentalMatrix B -
          fundamentalMatrix A * (1 - A) * fundamentalMatrix B := by
      rw [hleft, hright]
    _ = fundamentalMatrix A * ((1 - B) - (1 - A)) * fundamentalMatrix B := by
      noncomm_ring
    _ = fundamentalMatrix A * (A - B) * fundamentalMatrix B := by rw [hident]

/-- The exact disturbance equation for two discounted harmonic values.  The
source disturbance and the successor-operator disturbance are both propagated
by the first system's fundamental matrix. -/
theorem sub_eq_fundamentalMatrix_mulVec_perturbation {A B : Matrix ι ι ℝ}
    {b b' w w' : ι → ℝ} (hA : ‖A‖ < 1)
    (hw : DiscountedHarmonic A b w) (hw' : DiscountedHarmonic B b' w') :
    w - w' = fundamentalMatrix A *ᵥ (b - b' + (A - B) *ᵥ w') := by
  apply eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA
  rw [discountedHarmonic_iff_eq_add] at hw hw' ⊢
  calc
    w - w' = (b + A *ᵥ w) - (b' + B *ᵥ w') := congrArg₂ (· - ·) hw hw'
    _ = (b - b' + (A - B) *ᵥ w') + A *ᵥ (w - w') := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel

/-- A residual form of the harmonic disturbance bound. -/
theorem norm_sub_le_residual_div_of_discountedHarmonic {A B : Matrix ι ι ℝ}
    {b b' w w' : ι → ℝ} (hA : ‖A‖ < 1)
    (hw : DiscountedHarmonic A b w) (hw' : DiscountedHarmonic B b' w') :
    ‖w - w'‖ ≤ ‖b - b' + (A - B) *ᵥ w'‖ / (1 - ‖A‖) := by
  have hd : w - w' = (b - b' + (A - B) *ᵥ w') + A *ᵥ (w - w') := by
    rw [discountedHarmonic_iff_eq_add] at hw hw'
    calc
      w - w' = (b + A *ᵥ w) - (b' + B *ᵥ w') := congrArg₂ (· - ·) hw hw'
      _ = (b - b' + (A - B) *ᵥ w') + A *ᵥ (w - w') := by
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
  have hnorm : ‖w - w'‖ ≤ ‖A‖ * ‖w - w'‖ + ‖b - b' + (A - B) *ᵥ w'‖ := by
    calc
      ‖w - w'‖ = ‖(b - b' + (A - B) *ᵥ w') + A *ᵥ (w - w')‖ := congrArg norm hd
      _ ≤ ‖b - b' + (A - B) *ᵥ w'‖ + ‖A *ᵥ (w - w')‖ := norm_add_le _ _
      _ ≤ ‖b - b' + (A - B) *ᵥ w'‖ + ‖A‖ * ‖w - w'‖ :=
        add_le_add le_rfl (Matrix.linfty_opNorm_mulVec A (w - w'))
      _ = ‖A‖ * ‖w - w'‖ + ‖b - b' + (A - B) *ᵥ w'‖ := by ring
  apply (le_div_iff₀ (sub_pos.mpr hA)).2
  nlinarith

/-- Explicit source-and-operator stability of discounted harmonic values.
No contraction or uniqueness hypothesis is needed for the second system. -/
theorem norm_sub_discountedHarmonic_le {A B : Matrix ι ι ℝ} {b b' w w' : ι → ℝ}
    (hA : ‖A‖ < 1) (hw : DiscountedHarmonic A b w)
    (hw' : DiscountedHarmonic B b' w') :
    ‖w - w'‖ ≤ (‖b - b'‖ + ‖A - B‖ * ‖w'‖) / (1 - ‖A‖) := by
  have hres := norm_sub_le_residual_div_of_discountedHarmonic hA hw hw'
  have hc : ‖b - b' + (A - B) *ᵥ w'‖ ≤ ‖b - b'‖ + ‖A - B‖ * ‖w'‖ := by
    calc
      ‖b - b' + (A - B) *ᵥ w'‖ ≤ ‖b - b'‖ + ‖(A - B) *ᵥ w'‖ := norm_add_le _ _
      _ ≤ ‖b - b'‖ + ‖A - B‖ * ‖w'‖ :=
        add_le_add le_rfl (Matrix.linfty_opNorm_mulVec (A - B) w')
  exact hres.trans (div_le_div_of_nonneg_right hc (sub_pos.mpr hA).le)

/-! ### Affine weighted cyclic equations as discounted harmonic equations -/

variable {n : ℕ}

/-- An affine room law with zero terminal weight is exactly a discounted
harmonic equation whose matrix is the row-discounted successor matrix and
whose source is `1 - a`. -/
theorem branchFixed_zero_affine_iff_discountedHarmonic {φ : ℝ → ℝ}
    {e₀ e₁ e₂ a : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {v : ℝ} {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ e₀ e₁ e₂ a) :
    BranchFixed φ e₀ e₁ e₂ P (fun _ : Fin n => (0 : ℝ)) v w ↔
      DiscountedHarmonic (discountedSuccessor a P) (fun i => 1 - a i) w := by
  have hout (i : Fin n) : outside P (fun _ : Fin n => (0 : ℝ)) v w i =
      weightedOutside P w i := by
    simp [outside, weightedOutside]
  rw [discountedHarmonic_iff_eq_add]
  constructor
  · intro h
    funext i
    have hi := h i
    rw [hAff i, hout i] at hi
    simp only [Pi.add_apply]
    rw [discountedSuccessor_mulVec]
    change w i = (1 - a i) + a i * weightedOutside P w i
    linarith
  · intro h i
    have hi := congrFun h i
    simp only [Pi.add_apply] at hi
    rw [discountedSuccessor_mulVec] at hi
    change w i = (1 - a i) + a i * weightedOutside P w i at hi
    change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i)
      (outside P (fun _ : Fin n => (0 : ℝ)) v w i) (w i) = w i
    rw [hAff i, hout i]
    change 1 + a i * (weightedOutside P w i - 1) = w i
    linarith

/-- Duration-based weighted cyclic fixed points of an affine room law have the
same fundamental-matrix representation as discounted harmonic values. -/
theorem weightedCyclicFixedPoints_affine_iff_discountedHarmonic {φ : ℝ → ℝ}
    {d₁ d₂ d₀ a : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      DiscountedHarmonic (discountedSuccessor a P) (fun i => 1 - a i) w := by
  rw [weightedCyclicFixedPoints_iff_branchFixed (v := 0)]
  exact branchFixed_zero_affine_iff_discountedHarmonic hAff

/-- Under a strict operator-norm bound, an affine weighted cyclic fixed point
is exactly the fundamental matrix applied to `1 - a`. -/
theorem weightedCyclicFixedPoints_affine_iff_eq_fundamentalMatrix {φ : ℝ → ℝ}
    {d₁ d₂ d₀ a : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {w : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a)
    (hA : ‖discountedSuccessor a P‖ < 1) :
    WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w ↔
      w = fundamentalMatrix (discountedSuccessor a P) *ᵥ (fun i => 1 - a i) :=
  (weightedCyclicFixedPoints_affine_iff_discountedHarmonic hAff).trans
    (discountedHarmonic_iff_eq_fundamentalMatrix hA)

/-- Stability of two affine weighted cyclic fixed points under changes of the
local slopes and successor weights. -/
theorem norm_weightedCyclicFixedPoints_affine_sub_le {φ : ℝ → ℝ}
    {d₁ d₂ d₀ a a' : Fin n → ℝ} {P P' : Fin n → Fin n → ℝ} {w w' : Fin n → ℝ}
    (hAff : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a)
    (hAff' : RoomMapAffine φ (fun i => expFactor 1 (d₀ i))
      (fun i => expFactor 1 (d₁ i)) (fun i => expFactor 1 (d₂ i)) a')
    (hA : ‖discountedSuccessor a P‖ < 1)
    (hw : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P w)
    (hw' : WeightedCyclicFixedPoints φ d₁ d₂ d₀ P' w') :
    ‖w - w'‖ ≤
      (‖(fun i => 1 - a i) - (fun i => 1 - a' i)‖ +
        ‖discountedSuccessor a P - discountedSuccessor a' P'‖ * ‖w'‖) /
        (1 - ‖discountedSuccessor a P‖) :=
  norm_sub_discountedHarmonic_le hA
    ((weightedCyclicFixedPoints_affine_iff_discountedHarmonic hAff).1 hw)
    ((weightedCyclicFixedPoints_affine_iff_discountedHarmonic hAff').1 hw')

end

end SafeAgents.OpenHier.WeightedCyclicResolventStability

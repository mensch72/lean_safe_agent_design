import Trial.Rules.EndlessWeightedCyclicOperator
import Trial.Rules.EndlessWeightedCyclicResolventStability
import Mathlib

/-!
# Inverse positivity and comparison for discounted cyclic rooms

For an entrywise-nonnegative finite matrix, every Neumann power and hence the
fundamental matrix is entrywise nonnegative.  The second resolvent identity
then gives monotonicity in the successor matrix.  We derive residual comparison
and subsolution/fixed-point/supersolution sandwiches, and check them on two
explicit rational two-room systems.
-/

namespace SafeAgents.OpenHier.InversePositivity.M9

open scoped Matrix Matrix.Norms.Operator BigOperators
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.WeightedCyclicResolventStability

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise nonnegativity of a finite real matrix. -/
def EntrywiseNonneg (A : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ A i j

/-- Entrywise order on finite real matrices. -/
def EntrywiseLE (A B : Matrix ι ι ℝ) : Prop := ∀ i j, A i j ≤ B i j

/-- Pointwise order on source or value vectors. -/
def VectorLE (u v : ι → ℝ) : Prop := ∀ i, u i ≤ v i

/-- A nonnegative matrix has nonnegative powers. -/
theorem pow_entrywiseNonneg {A : Matrix ι ι ℝ} (hA : EntrywiseNonneg A) (k : ℕ) :
    EntrywiseNonneg (A ^ k) := by
  induction k with
  | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

omit [DecidableEq ι] in
/-- Products preserve entrywise nonnegativity. -/
theorem mul_entrywiseNonneg {A B : Matrix ι ι ℝ}
    (hA : EntrywiseNonneg A) (hB : EntrywiseNonneg B) :
    EntrywiseNonneg (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

omit [Fintype ι] [DecidableEq ι] in
/-- The difference of an entrywise ordered pair is nonnegative. -/
theorem sub_entrywiseNonneg {A B : Matrix ι ι ℝ} (hAB : EntrywiseLE A B) :
    EntrywiseNonneg (B - A) := by
  intro i j
  simp only [Matrix.sub_apply]
  linarith [hAB i j]

/-- Multiplication by a nonnegative matrix preserves vector nonnegativity. -/
theorem mulVec_nonneg_of_entrywiseNonneg {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : EntrywiseNonneg A) (hb : ∀ i, 0 ≤ b i) (i : ι) :
    0 ≤ (A *ᵥ b) i := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hb j)

/-- Multiplication by a nonnegative matrix is monotone on vectors. -/
theorem mulVec_mono_of_entrywiseNonneg {A : Matrix ι ι ℝ} {b c : ι → ℝ}
    (hA : EntrywiseNonneg A) (hbc : VectorLE b c) : VectorLE (A *ᵥ b) (A *ᵥ c) := by
  intro i
  simp only [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hbc j) (hA i j)

/-- The Neumann fundamental matrix of a nonnegative matrix is nonnegative.
No convergence hypothesis is needed: in the nonsummable case the `tsum` is zero. -/
theorem fundamentalMatrix_entrywiseNonneg {A : Matrix ι ι ℝ}
    (hA : EntrywiseNonneg A) : EntrywiseNonneg (fundamentalMatrix A) := by
  intro i j
  unfold fundamentalMatrix
  by_cases hs : Summable (fun k : ℕ => A ^ k)
  · have h₁ : (∑' k : ℕ, A ^ k) i = ∑' k : ℕ, (A ^ k) i :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i).map_tsum hs
    have hsᵢ : Summable (fun k : ℕ => (A ^ k) i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i).summable hs
    have h₂ : (∑' k : ℕ, (A ^ k) i) j = ∑' k : ℕ, (A ^ k) i j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).map_tsum hsᵢ
    rw [h₁, h₂]
    exact tsum_nonneg fun k => pow_entrywiseNonneg hA k i j
  · rw [tsum_eq_zero_of_not_summable hs]
    exact le_rfl

/-- A uniform nonnegative row-sum bound bounds the `L∞` operator norm. -/
theorem norm_le_of_entrywiseNonneg_of_row_sum_le {A : Matrix ι ι ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hA : EntrywiseNonneg A)
    (hrow : ∀ i, (∑ j, A i j) ≤ K) : ‖A‖ ≤ K := by
  rw [Matrix.linfty_opNorm_def]
  let K' : NNReal := ⟨K, hK⟩
  change _ ≤ (K' : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, K']
  change (∑ j, |A i j|) ≤ K
  calc
    (∑ j, |A i j|) = ∑ j, A i j := by
      apply Finset.sum_congr rfl
      intro j _
      exact abs_of_nonneg (hA i j)
    _ ≤ K := hrow i

/-- Nonnegative rows uniformly bounded by `K < 1` give a strict contraction. -/
theorem norm_lt_one_of_entrywiseNonneg_of_row_sum_le {A : Matrix ι ι ℝ} {K : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) (hA : EntrywiseNonneg A)
    (hrow : ∀ i, (∑ j, A i j) ≤ K) : ‖A‖ < 1 :=
  (norm_le_of_entrywiseNonneg_of_row_sum_le hK₀ hA hrow).trans_lt hK₁

/-- On a finite room type, strict inequality in every nonnegative row sum is
enough for a strict contraction; the maximum row sum supplies a uniform bound. -/
theorem norm_lt_one_of_entrywiseNonneg_of_row_sum_lt_one {A : Matrix ι ι ℝ}
    (hA : EntrywiseNonneg A) (hrow : ∀ i, (∑ j, A i j) < 1) : ‖A‖ < 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
      simp [Matrix.linfty_opNorm_def]
  | inr h =>
      obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ∑ j, A i j)
      exact norm_lt_one_of_entrywiseNonneg_of_row_sum_le
        (Finset.sum_nonneg fun j _ => hA i j) (hrow i) hA (fun k => hi k)

/-- The fundamental matrix is entrywise monotone in the successor matrix.
The proof is the second resolvent identity: the difference is a product of
three entrywise-nonnegative matrices. -/
theorem fundamentalMatrix_mono {A B : Matrix ι ι ℝ}
    (hA₀ : EntrywiseNonneg A) (hB₀ : EntrywiseNonneg B) (hAB : EntrywiseLE A B)
    (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    EntrywiseLE (fundamentalMatrix A) (fundamentalMatrix B) := by
  intro i j
  have hEq := fundamentalMatrix_sub_fundamentalMatrix hB hA
  have hEntry := congrArg (fun M : Matrix ι ι ℝ => M i j) hEq
  simp only [Matrix.sub_apply] at hEntry
  have hNonneg : EntrywiseNonneg
      (fundamentalMatrix B * (B - A) * fundamentalMatrix A) :=
    mul_entrywiseNonneg
      (mul_entrywiseNonneg (fundamentalMatrix_entrywiseNonneg hB₀)
        (sub_entrywiseNonneg hAB))
      (fundamentalMatrix_entrywiseNonneg hA₀)
  have hNonnegij := hNonneg i j
  rw [← hEntry] at hNonnegij
  linarith

/-- Fundamental-matrix values are monotone in a nonnegative source. -/
theorem fundamentalMatrix_mulVec_mono_source {A : Matrix ι ι ℝ} {b c : ι → ℝ}
    (hA : EntrywiseNonneg A) (hbc : VectorLE b c) :
    VectorLE (fundamentalMatrix A *ᵥ b) (fundamentalMatrix A *ᵥ c) :=
  mulVec_mono_of_entrywiseNonneg (fundamentalMatrix_entrywiseNonneg hA) hbc

/-- Fundamental-matrix values are monotone in the successor matrix when the
source is nonnegative. -/
theorem fundamentalMatrix_mulVec_mono_matrix {A B : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hB₀ : EntrywiseNonneg B) (hAB : EntrywiseLE A B)
    (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) (hb : ∀ i, 0 ≤ b i) :
    VectorLE (fundamentalMatrix A *ᵥ b) (fundamentalMatrix B *ᵥ b) := by
  intro i
  simp only [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (fundamentalMatrix_mono hA₀ hB₀ hAB hA hB i j) (hb j)

/-- Nonnegative sources have nonnegative discounted harmonic values. -/
theorem fundamentalMatrix_mulVec_nonneg {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : EntrywiseNonneg A) (hb : ∀ i, 0 ≤ b i) (i : ι) :
    0 ≤ (fundamentalMatrix A *ᵥ b) i :=
  mulVec_nonneg_of_entrywiseNonneg (fundamentalMatrix_entrywiseNonneg hA) hb i

/-- Applying the fundamental matrix to the residual recovers the vector. -/
theorem fundamentalMatrix_mulVec_residual {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (w : ι → ℝ) : fundamentalMatrix A *ᵥ (w - A *ᵥ w) = w := by
  symm
  apply eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA
  unfold DiscountedHarmonic
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Residual comparison: `b ≤ (I - A) w` implies `N(A)b ≤ w`. -/
theorem fundamentalMatrix_mulVec_le_of_le_residual {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1) (h : VectorLE b (w - A *ᵥ w)) :
    VectorLE (fundamentalMatrix A *ᵥ b) w := by
  rw [← fundamentalMatrix_mulVec_residual hA w]
  exact fundamentalMatrix_mulVec_mono_source hA₀ h

/-- The dual residual comparison: `(I - A) u ≤ b` implies `u ≤ N(A)b`. -/
theorem le_fundamentalMatrix_mulVec_of_residual_le {A : Matrix ι ι ℝ} {b u : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1) (h : VectorLE (u - A *ᵥ u) b) :
    VectorLE u (fundamentalMatrix A *ᵥ b) := by
  rw [← fundamentalMatrix_mulVec_residual hA u]
  exact fundamentalMatrix_mulVec_mono_source hA₀ h

/-- A nonnegative source is bounded above by its discounted harmonic value. -/
theorem le_fundamentalMatrix_mulVec_of_nonneg {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1) (hb : ∀ i, 0 ≤ b i) :
    VectorLE b (fundamentalMatrix A *ᵥ b) := by
  have hprod : EntrywiseNonneg (fundamentalMatrix A * A) :=
    mul_entrywiseNonneg (fundamentalMatrix_entrywiseNonneg hA₀) hA₀
  intro i
  have hEq := congrArg (fun M : Matrix ι ι ℝ => (M *ᵥ b) i)
    (fundamentalMatrix_eq_one_add_mul hA (A := A))
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hEq
  simp only [Pi.add_apply] at hEq
  have hn := mulVec_nonneg_of_entrywiseNonneg hprod hb i
  linarith

/-- A nonnegative residual lower bound compares the source itself with `w`. -/
theorem le_of_nonneg_of_le_residual {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1) (hb : ∀ i, 0 ≤ b i)
    (h : VectorLE b (w - A *ᵥ w)) : VectorLE b w := by
  intro i
  exact (le_fundamentalMatrix_mulVec_of_nonneg hA₀ hA hb i).trans
    (fundamentalMatrix_mulVec_le_of_le_residual hA₀ hA h i)

/-- `u` is a discounted subsolution when `u ≤ b + Au`. -/
def IsDiscountedSubsolution (A : Matrix ι ι ℝ) (b u : ι → ℝ) : Prop :=
  VectorLE u (b + A *ᵥ u)

/-- `v` is a discounted supersolution when `b + Av ≤ v`. -/
def IsDiscountedSupersolution (A : Matrix ι ι ℝ) (b v : ι → ℝ) : Prop :=
  VectorLE (b + A *ᵥ v) v

/-- A subsolution lies below the fundamental-matrix solution. -/
theorem IsDiscountedSubsolution.le_fundamentalMatrix {A : Matrix ι ι ℝ} {b u : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1)
    (hu : IsDiscountedSubsolution A b u) :
    VectorLE u (fundamentalMatrix A *ᵥ b) := by
  apply le_fundamentalMatrix_mulVec_of_residual_le hA₀ hA
  intro i
  have hi := hu i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- The fundamental-matrix solution lies below a supersolution. -/
theorem fundamentalMatrix_le_IsDiscountedSupersolution {A : Matrix ι ι ℝ} {b v : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1)
    (hv : IsDiscountedSupersolution A b v) :
    VectorLE (fundamentalMatrix A *ᵥ b) v := by
  apply fundamentalMatrix_mulVec_le_of_le_residual hA₀ hA
  intro i
  have hi := hv i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- The comparison sandwich: every subsolution is below the unique discounted
harmonic fixed point, which is below every supersolution. -/
theorem subsolution_le_fixedPoint_le_supersolution {A : Matrix ι ι ℝ} {b u w v : ι → ℝ}
    (hA₀ : EntrywiseNonneg A) (hA : ‖A‖ < 1)
    (hu : IsDiscountedSubsolution A b u) (hw : DiscountedHarmonic A b w)
    (hv : IsDiscountedSupersolution A b v) :
    VectorLE u w ∧ VectorLE w v := by
  have hwEq := eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA hw
  constructor
  · rw [hwEq]
    exact hu.le_fundamentalMatrix hA₀ hA
  · rw [hwEq]
    exact fundamentalMatrix_le_IsDiscountedSupersolution hA₀ hA hv

/-! ### Two explicit rational two-room systems -/

/-- The larger explicit successor matrix `[[0, 1/4], [1/8, 0]]`. -/
def posA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 4; 1 / 8, 0]

/-- A strictly smaller explicit successor matrix. -/
def smallA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 8; 1 / 16, 0]

/-- The exact fundamental matrix of `posA`. -/
def posGreen : Matrix (Fin 2) (Fin 2) ℝ :=
  !![32 / 31, 8 / 31; 4 / 31, 32 / 31]

/-- The exact fundamental matrix of `smallA`. -/
def smallGreen : Matrix (Fin 2) (Fin 2) ℝ :=
  !![128 / 127, 16 / 127; 8 / 127, 128 / 127]

/-- The common explicit source `(1, 2)`. -/
def posSource : Fin 2 → ℝ := ![1, 2]

/-- The exact value `N(posA) • posSource`. -/
def posValue : Fin 2 → ℝ := ![48 / 31, 68 / 31]

/-- The zero subsolution. -/
def posSub : Fin 2 → ℝ := ![0, 0]

/-- An explicit strict supersolution `(2, 3)`. -/
def posSuper : Fin 2 → ℝ := ![2, 3]

theorem posA_nonneg : EntrywiseNonneg posA := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [posA]

theorem smallA_nonneg : EntrywiseNonneg smallA := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [smallA]

theorem smallA_le_posA : EntrywiseLE smallA posA := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [smallA, posA]

theorem posA_row_sum_lt_one (i : Fin 2) : (∑ j, posA i j) < 1 := by
  fin_cases i <;> norm_num [posA, Fin.sum_univ_two]

theorem smallA_row_sum_lt_one (i : Fin 2) : (∑ j, smallA i j) < 1 := by
  fin_cases i <;> norm_num [smallA, Fin.sum_univ_two]

theorem posA_row_sum_le (i : Fin 2) : (∑ j, posA i j) ≤ 1 / 4 := by
  fin_cases i <;> norm_num [posA, Fin.sum_univ_two]

theorem smallA_row_sum_le (i : Fin 2) : (∑ j, smallA i j) ≤ 1 / 8 := by
  fin_cases i <;> norm_num [smallA, Fin.sum_univ_two]

/-- The direct finite row-sum criterion proves contraction of the larger matrix. -/
theorem posA_norm_lt_one : ‖posA‖ < 1 :=
  norm_lt_one_of_entrywiseNonneg_of_row_sum_lt_one posA_nonneg posA_row_sum_lt_one

/-- The uniform `1/8` bound independently proves contraction of the smaller matrix. -/
theorem smallA_norm_lt_one : ‖smallA‖ < 1 :=
  norm_lt_one_of_entrywiseNonneg_of_row_sum_le (K := 1 / 8)
    (by norm_num) (by norm_num) smallA_nonneg smallA_row_sum_le

/-- Direct rational inversion gives the larger Green matrix. -/
theorem posA_fundamentalMatrix : fundamentalMatrix posA = posGreen := by
  rw [fundamentalMatrix_eq_inv posA_norm_lt_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, posA, posGreen, Matrix.sub_apply, Matrix.one_apply]

/-- Direct rational inversion gives the smaller Green matrix. -/
theorem smallA_fundamentalMatrix : fundamentalMatrix smallA = smallGreen := by
  rw [fundamentalMatrix_eq_inv smallA_norm_lt_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.det_fin_two,
      Matrix.adjugate_fin_two, smallA, smallGreen, Matrix.sub_apply, Matrix.one_apply]

/-- All four entries of the explicit larger Green matrix are nonnegative. -/
theorem posGreen_numeric_nonneg :
    0 ≤ fundamentalMatrix posA 0 0 ∧ 0 ≤ fundamentalMatrix posA 0 1 ∧
      0 ≤ fundamentalMatrix posA 1 0 ∧ 0 ≤ fundamentalMatrix posA 1 1 := by
  rw [posA_fundamentalMatrix]
  norm_num [posGreen]

/-- The general resolvent-monotonicity theorem specializes to the two explicit
successor matrices. -/
theorem smallA_fundamentalMatrix_le_posA :
    EntrywiseLE (fundamentalMatrix smallA) (fundamentalMatrix posA) :=
  fundamentalMatrix_mono smallA_nonneg posA_nonneg smallA_le_posA
    smallA_norm_lt_one posA_norm_lt_one

/-- All four entrywise comparisons follow from the general theorem, with the
larger Green matrix evaluated as explicit rational numbers. -/
theorem smallGreen_le_posGreen_numeric :
    fundamentalMatrix smallA 0 0 ≤ 32 / 31 ∧
      fundamentalMatrix smallA 0 1 ≤ 8 / 31 ∧
      fundamentalMatrix smallA 1 0 ≤ 4 / 31 ∧
      fundamentalMatrix smallA 1 1 ≤ 32 / 31 := by
  have h := smallA_fundamentalMatrix_le_posA
  rw [posA_fundamentalMatrix] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [posGreen] using h 0 0
  · simpa [posGreen] using h 0 1
  · simpa [posGreen] using h 1 0
  · simpa [posGreen] using h 1 1

/-- The explicit source is mapped to the stated exact value. -/
theorem posA_fundamentalMatrix_mulVec :
    fundamentalMatrix posA *ᵥ posSource = posValue := by
  rw [posA_fundamentalMatrix]
  funext i
  fin_cases i <;>
    norm_num [posGreen, posSource, posValue, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two]

theorem posSource_nonneg (i : Fin 2) : 0 ≤ posSource i := by
  fin_cases i <;> norm_num [posSource]

/-- Value monotonicity in the successor matrix, again specialized to the
explicit nonnegative source. -/
theorem smallA_value_le_posValue :
    VectorLE (fundamentalMatrix smallA *ᵥ posSource) posValue := by
  rw [← posA_fundamentalMatrix_mulVec]
  exact fundamentalMatrix_mulVec_mono_matrix smallA_nonneg posA_nonneg smallA_le_posA
    smallA_norm_lt_one posA_norm_lt_one posSource_nonneg

theorem posSub_subsolution : IsDiscountedSubsolution posA posSource posSub := by
  intro i
  fin_cases i <;>
    norm_num [IsDiscountedSubsolution, VectorLE, posA, posSource, posSub,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

theorem posSuper_supersolution : IsDiscountedSupersolution posA posSource posSuper := by
  intro i
  fin_cases i <;>
    norm_num [IsDiscountedSupersolution, VectorLE, posA, posSource, posSuper,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Pi.add_apply]

theorem posValue_discountedHarmonic : DiscountedHarmonic posA posSource posValue := by
  rw [discountedHarmonic_iff_eq_fundamentalMatrix posA_norm_lt_one]
  exact posA_fundamentalMatrix_mulVec.symm

/-- The general comparison sandwich holds for the explicit zero subsolution,
the exact fixed point, and the explicit supersolution. -/
theorem pos_comparison_sandwich :
    VectorLE posSub posValue ∧ VectorLE posValue posSuper := by
  exact subsolution_le_fixedPoint_le_supersolution posA_nonneg posA_norm_lt_one
    posSub_subsolution posValue_discountedHarmonic posSuper_supersolution

/-- Both coordinates of the explicit sandwich, checked as rational inequalities. -/
theorem pos_comparison_numeric :
    0 ≤ 48 / 31 ∧ 48 / 31 ≤ 2 ∧ 0 ≤ 68 / 31 ∧ 68 / 31 ≤ 3 := by
  norm_num

end

end SafeAgents.OpenHier.InversePositivity.M9

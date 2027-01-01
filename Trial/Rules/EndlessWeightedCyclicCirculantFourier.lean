import Trial.Rules.EndlessWeightedCyclicCirculantSpectral
import Mathlib

namespace SafeAgents.OpenHier.CirculantFourierM10

open scoped Matrix Matrix.Norms.Operator BigOperators
open SafeAgents.OpenHier.CirculantSpectralM7
open SafeAgents.OpenHier.WeightedCyclicOperator

noncomputable section

/-- The complexification of the repository's equally discounted directed cycle. -/
def complexEqualDiscountCycle {n : ℕ} (lam : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (equalDiscountCycle (n := n) lam).map (fun x : ℝ => (x : ℂ))

theorem equalDiscountCycle_apply_successor {n : ℕ} (lam : ℝ) (i : Fin n) :
    equalDiscountCycle (n := n) lam i (cycleSucc i) = lam := by
  rw [equalDiscountCycle]
  calc
    discountedSuccessor (fun _ => lam) cycleRow i (cycleSucc i) =
        lam * cycleRow i (cycleSucc i) := by
      simpa only using (discountedSuccessor_apply (fun _ : Fin n => lam)
        (show Fin n → Fin n → ℝ from cycleRow) i (cycleSucc i))
    _ = lam := by simp [cycleRow]

theorem equalDiscountCycle_apply_of_ne_successor {n : ℕ} (lam : ℝ)
    (i j : Fin n) (hji : j ≠ cycleSucc i) :
    equalDiscountCycle (n := n) lam i j = 0 := by
  rw [equalDiscountCycle]
  calc
    discountedSuccessor (fun _ => lam) cycleRow i j = lam * cycleRow i j := by
      simpa only using (discountedSuccessor_apply (fun _ : Fin n => lam)
        (show Fin n → Fin n → ℝ from cycleRow) i j)
    _ = 0 := by simp [cycleRow, hji]

theorem complexEqualDiscountCycle_mulVec {n : ℕ} (lam : ℝ) (w : Fin n → ℂ) :
    complexEqualDiscountCycle lam *ᵥ w = fun i => (lam : ℂ) * w (cycleSucc i) := by
  classical
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  change (∑ j, (equalDiscountCycle (n := n) lam i j : ℂ) * w j) =
    (lam : ℂ) * w (cycleSucc i)
  rw [Finset.sum_eq_single (cycleSucc i)]
  · have hentry : equalDiscountCycle (n := n) lam i (cycleSucc i) = lam :=
      equalDiscountCycle_apply_successor lam i
    rw [hentry]
  · intro j _ hji
    have hentry : equalDiscountCycle (n := n) lam i j = 0 :=
      equalDiscountCycle_apply_of_ne_successor lam i j hji
    rw [hentry]
    simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The primitive `n`-th root used for the directed-cycle Fourier modes. -/
def primitiveCycleRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- The root indexing mode `k`; these roots are distinct for `k : Fin n`. -/
def cycleRoot {n : ℕ} (k : Fin n) : ℂ := primitiveCycleRoot n ^ k.val

/-- The complex character vector of mode `k`, normalized to be `1` at room zero. -/
def fourierVec {n : ℕ} (k : Fin n) : Fin n → ℂ :=
  fun i => cycleRoot k ^ i.val

theorem isPrimitiveRoot_primitiveCycleRoot {n : ℕ} [NeZero n] :
    IsPrimitiveRoot (primitiveCycleRoot n) n := by
  simpa [primitiveCycleRoot] using Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem cycleRoot_pow_card {n : ℕ} [NeZero n] (k : Fin n) :
    cycleRoot k ^ n = 1 := by
  rw [cycleRoot, ← pow_mul, mul_comm, pow_mul,
    isPrimitiveRoot_primitiveCycleRoot.pow_eq_one, one_pow]

theorem cycleRoot_ne_zero {n : ℕ} (k : Fin n) : cycleRoot k ≠ 0 := by
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

theorem cycleRoot_injective {n : ℕ} [NeZero n] :
    Function.Injective (fun k : Fin n => cycleRoot k) := by
  intro k l hkl
  apply Fin.ext
  exact (isPrimitiveRoot_primitiveCycleRoot (n := n)).pow_inj k.isLt l.isLt hkl

@[simp] theorem fourierVec_apply_zero {n : ℕ} [NeZero n] (k : Fin n) :
    fourierVec k 0 = 1 := by
  simp [fourierVec]

theorem fourierVec_ne_zero {n : ℕ} [NeZero n] (k : Fin n) :
    fourierVec (n := n) k ≠ 0 := by
  intro h
  have h0 : (1 : ℂ) = 0 := by
    simpa using congrFun h (0 : Fin n)
  exact one_ne_zero h0

/-- The character identity, including the wrap from the last room to room zero. -/
theorem fourierVec_cycleSucc {n : ℕ} [NeZero n] (k i : Fin n) :
    fourierVec k (cycleSucc i) = cycleRoot k * fourierVec k i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change cycleRoot k ^ (finRotate (m + 1) i).val = _
  rw [coe_finRotate]
  split_ifs with hi
  · have hiv : i.val = m := by
      simpa using congrArg Fin.val hi
    simp only [pow_zero]
    rw [show fourierVec k i = cycleRoot k ^ m by simp [fourierVec, hiv]]
    rw [mul_comm, ← pow_succ]
    exact (cycleRoot_pow_card k).symm
  · simp only [fourierVec, pow_succ]
    ring

/-- Mode `k` has eigenvalue `lam * cycleRoot k`. -/
theorem complexEqualDiscountCycle_mulVec_fourierVec {n : ℕ} [NeZero n]
    (lam : ℝ) (k : Fin n) :
    complexEqualDiscountCycle (n := n) lam *ᵥ fourierVec k =
      ((lam : ℂ) * cycleRoot k) • fourierVec k := by
  rw [complexEqualDiscountCycle_mulVec]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [fourierVec_cycleSucc]
  ring

theorem cycleEigenvalue_injective {n : ℕ} [NeZero n] {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (fun k : Fin n => (lam : ℂ) * cycleRoot k) := by
  intro k l hkl
  apply cycleRoot_injective
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam) hkl

/-- At unit discount the `n` characters are linearly independent, since their
roots of unity are pairwise distinct. -/
theorem linearIndependent_fourierVec {n : ℕ} [NeZero n] :
    LinearIndependent ℂ (fun k : Fin n => fourierVec (n := n) k) := by
  let f : Module.End ℂ (Fin n → ℂ) := (complexEqualDiscountCycle (n := n) 1).mulVecLin
  refine Module.End.eigenvectors_linearIndependent' f cycleRoot cycleRoot_injective _ ?_
  intro k
  refine ⟨?_, fourierVec_ne_zero k⟩
  simpa [f] using complexEqualDiscountCycle_mulVec_fourierVec (n := n) 1 k

/-- The normalized characters form a complex basis of the room-value space. -/
noncomputable def fourierBasis {n : ℕ} [NeZero n] :
    Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_fourierVec (by simp)

@[simp] theorem fourierBasis_apply {n : ℕ} [NeZero n] (k : Fin n) :
    fourierBasis (n := n) k = fourierVec k := by
  simp [fourierBasis]

/-- The row-sum norm bound also holds for negative discounts. -/
theorem norm_equalDiscountCycle_le_abs {n : ℕ} (lam : ℝ) :
    ‖equalDiscountCycle (n := n) lam‖ ≤ |lam| := by
  classical
  rw [Matrix.linfty_opNorm_def]
  let K' : NNReal := ⟨|lam|, abs_nonneg lam⟩
  change _ ≤ (K' : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, K']
  change (∑ j, |equalDiscountCycle (n := n) lam i j|) ≤ |lam|
  calc
    (∑ j, |equalDiscountCycle (n := n) lam i j|) =
        ∑ j, |lam| * cycleRow i j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = cycleSucc i
      · subst j
        rw [equalDiscountCycle_apply_successor]
        simp [cycleRow]
      · rw [equalDiscountCycle_apply_of_ne_successor lam i j hji]
        simp [cycleRow, hji]
    _ = |lam| * ∑ j, cycleRow i j := by rw [Finset.mul_sum]
    _ ≤ |lam| := by rw [cycleRow_sum, mul_one]

theorem eq_zero_of_cycle_fixed_of_abs_lt_one {n : ℕ} {lam : ℝ}
    (hlam : |lam| < 1) {w : Fin n → ℝ}
    (hw : w = equalDiscountCycle lam *ᵥ w) : w = 0 := by
  exact eq_zero_of_eq_mulVec_of_norm_lt_one
    (lt_of_le_of_lt (norm_equalDiscountCycle_le_abs lam) hlam) hw

theorem eq_step_of_complex_cycle_fixed {n : ℕ} {lam : ℝ} {w : Fin n → ℂ}
    (hw : w = complexEqualDiscountCycle lam *ᵥ w) (i : Fin n) :
    w i = (lam : ℂ) * w (cycleSucc i) := by
  have hi := congrFun hw i
  rw [complexEqualDiscountCycle_mulVec] at hi
  exact hi

theorem re_eq_of_complex_cycle_fixed {n : ℕ} {lam : ℝ} {w : Fin n → ℂ}
    (hw : w = complexEqualDiscountCycle lam *ᵥ w) :
    (fun i => (w i).re) = equalDiscountCycle lam *ᵥ (fun i => (w i).re) := by
  rw [equalDiscountCycle_mulVec]
  funext i
  have hi := congrArg Complex.re (eq_step_of_complex_cycle_fixed hw i)
  simpa [Complex.mul_re] using hi

theorem im_eq_of_complex_cycle_fixed {n : ℕ} {lam : ℝ} {w : Fin n → ℂ}
    (hw : w = complexEqualDiscountCycle lam *ᵥ w) :
    (fun i => (w i).im) = equalDiscountCycle lam *ᵥ (fun i => (w i).im) := by
  rw [equalDiscountCycle_mulVec]
  funext i
  have hi := congrArg Complex.im (eq_step_of_complex_cycle_fixed hw i)
  simpa [Complex.mul_im] using hi

theorem eq_zero_of_complex_cycle_fixed_of_abs_lt_one {n : ℕ} {lam : ℝ}
    (hlam : |lam| < 1) {w : Fin n → ℂ}
    (hw : w = complexEqualDiscountCycle lam *ᵥ w) : w = 0 := by
  have hre := eq_zero_of_cycle_fixed_of_abs_lt_one hlam (re_eq_of_complex_cycle_fixed hw)
  have him := eq_zero_of_cycle_fixed_of_abs_lt_one hlam (im_eq_of_complex_cycle_fixed hw)
  funext i
  apply Complex.ext
  · simpa using congrFun hre i
  · simpa using congrFun him i

/-- A constant complex vector on the rooms. -/
def complexConstantVec {n : ℕ} (c : ℂ) : Fin n → ℂ := fun _ => c

/-- The complex kernel of `I - A`, for the complexified directed cycle. -/
def complexHarmonicSpace {n : ℕ} (lam : ℝ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (1 - complexEqualDiscountCycle lam).mulVecLin

theorem mem_complexHarmonicSpace_iff {n : ℕ} {lam : ℝ} {w : Fin n → ℂ} :
    w ∈ complexHarmonicSpace lam ↔ w = complexEqualDiscountCycle lam *ᵥ w := by
  simp [complexHarmonicSpace, LinearMap.mem_ker, sub_eq_zero]

theorem complexConstantVec_ne_zero {n : ℕ} [NeZero n] {c : ℂ} (hc : c ≠ 0) :
    complexConstantVec (n := n) c ≠ 0 := by
  intro h
  have hi := congrFun h 0
  simp [complexConstantVec] at hi
  exact hc hi

theorem complexConstantVec_mem_harmonicSpace_one {n : ℕ} (c : ℂ) :
    complexConstantVec (n := n) c ∈ complexHarmonicSpace (n := n) 1 := by
  rw [mem_complexHarmonicSpace_iff, complexEqualDiscountCycle_mulVec]
  funext i
  simp [complexConstantVec]

/-- A complex vector invariant under the directed successor is constant. -/
theorem eq_const_of_complex_cycle_fixed {n : ℕ} [NeZero n] {w : Fin n → ℂ}
    (h : ∀ i, w i = w (cycleSucc i)) (i : Fin n) : w i = w 0 := by
  apply Complex.ext
  · exact eq_const_of_cycle_fixed (w := fun i => (w i).re)
      (fun i => congrArg Complex.re (h i)) i
  · exact eq_const_of_cycle_fixed (w := fun i => (w i).im)
      (fun i => congrArg Complex.im (h i)) i

/-- At unit discount the complex harmonic space is precisely the constant line. -/
theorem complexHarmonicSpace_one_eq_span {n : ℕ} [NeZero n] :
    complexHarmonicSpace (n := n) 1 =
      Submodule.span ℂ {complexConstantVec (n := n) 1} := by
  apply le_antisymm
  · intro w hw
    rw [mem_complexHarmonicSpace_iff] at hw
    have hstep : ∀ i, w i = w (cycleSucc i) := by
      intro i
      have hi := congrFun hw i
      rw [complexEqualDiscountCycle_mulVec] at hi
      simpa using hi
    rw [Submodule.mem_span_singleton]
    refine ⟨w 0, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, complexConstantVec, mul_one]
    exact (eq_const_of_complex_cycle_fixed hstep i).symm
  · intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hc : c • complexConstantVec (n := n) 1 = complexConstantVec (n := n) c := by
      funext i
      simp [complexConstantVec]
    rw [hc]
    exact complexConstantVec_mem_harmonicSpace_one c

theorem finrank_complexHarmonicSpace_one {n : ℕ} [NeZero n] :
    Module.finrank ℂ (complexHarmonicSpace (n := n) 1) = 1 := by
  rw [complexHarmonicSpace_one_eq_span]
  exact finrank_span_singleton (complexConstantVec_ne_zero (by norm_num : (1 : ℂ) ≠ 0))

theorem complexHarmonicSpace_eq_bot_of_abs_lt_one {n : ℕ} {lam : ℝ}
    (hlam : |lam| < 1) : complexHarmonicSpace (n := n) lam = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  exact eq_zero_of_complex_cycle_fixed_of_abs_lt_one hlam
    (mem_complexHarmonicSpace_iff.mp hw)

theorem finrank_complexHarmonicSpace_eq_zero_of_abs_lt_one {n : ℕ} {lam : ℝ}
    (hlam : |lam| < 1) :
    Module.finrank ℂ (complexHarmonicSpace (n := n) lam) = 0 := by
  rw [complexHarmonicSpace_eq_bot_of_abs_lt_one hlam]
  simp

/-- In the eight-room cycle, mode two has root `I`. -/
theorem cycleRoot_eight_mode_two : cycleRoot (2 : Fin 8) = Complex.I := by
  change (Complex.exp (2 * Real.pi * Complex.I / (8 : ℂ))) ^ 2 = Complex.I
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_div_two_mul_I using 1
  push_cast
  ring

/-- The corresponding character is an explicit eight-coordinate vector. -/
theorem fourierVec_eight_mode_two :
    fourierVec (2 : Fin 8) =
      ![1, Complex.I, -1, -Complex.I, 1, Complex.I, -1, -Complex.I] := by
  funext i
  fin_cases i <;>
    norm_num [fourierVec, cycleRoot_eight_mode_two, pow_succ, Complex.I_sq]

/-- Numeric eigencheck beyond the repository's examples through `n = 6`. -/
theorem cycle8_mode2_numeric_eigen :
    complexEqualDiscountCycle (n := 8) (1 / 2) *ᵥ fourierVec (2 : Fin 8) =
      (((1 / 2 : ℝ) : ℂ) * Complex.I) •
        (![1, Complex.I, -1, -Complex.I, 1, Complex.I, -1, -Complex.I] : Fin 8 → ℂ) := by
  rw [complexEqualDiscountCycle_mulVec_fourierVec, cycleRoot_eight_mode_two,
    fourierVec_eight_mode_two]

theorem cycle8_unit_harmonic_finrank :
    Module.finrank ℂ (complexHarmonicSpace (n := 8) 1) = 1 := by
  exact finrank_complexHarmonicSpace_one

theorem cycle8_half_harmonic_finrank :
    Module.finrank ℂ (complexHarmonicSpace (n := 8) (1 / 2)) = 0 := by
  apply finrank_complexHarmonicSpace_eq_zero_of_abs_lt_one
  norm_num

end

end SafeAgents.OpenHier.CirculantFourierM10

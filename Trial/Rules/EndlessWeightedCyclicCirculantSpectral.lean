import Trial.Rules.EndlessWeightedCyclicOperator
import Mathlib

namespace SafeAgents.OpenHier.CirculantSpectralM7

open scoped Matrix Matrix.Norms.Operator BigOperators
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.WeightedCyclicCoupling

noncomputable section

/-- The successor map on a finite cyclic row of rooms. -/
def cycleSucc {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- The unweighted directed-cycle successor matrix. -/
def cycleRow {n : ℕ} : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j = cycleSucc i then 1 else 0

/-- A common discount applied to every row of the directed cycle. -/
def equalDiscountCycle {n : ℕ} (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  discountedSuccessor (fun _ => lam) cycleRow

theorem equalDiscountCycle_mulVec {n : ℕ} (lam : ℝ) (w : Fin n → ℝ) :
    equalDiscountCycle lam *ᵥ w = fun i => lam * w (cycleSucc i) := by
  classical
  rw [show equalDiscountCycle lam *ᵥ w =
    (fun i => lam * weightedOutside cycleRow w i) from
      discountedSuccessor_mulVec (fun _ => lam) cycleRow w]
  funext i
  change lam * (cycleRow *ᵥ w) i = lam * w (cycleSucc i)
  congr 1
  rw [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (cycleSucc i)]
  · simp [cycleRow]
  · intro j _ hji
    simp [cycleRow, hji]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem cycleSucc_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    cycleSucc i = i + 1 := by
  simpa [cycleSucc] using (finRotate_apply (n := n) i)

theorem cycleRow_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ cycleRow i j := by
  simp [cycleRow]
  split <;> norm_num

theorem cycleRow_sum {n : ℕ} (i : Fin n) : ∑ j, cycleRow i j = 1 := by
  classical
  rw [Finset.sum_eq_single (cycleSucc i)]
  · simp [cycleRow]
  · intro j _ hji
    simp [cycleRow, hji]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem norm_equalDiscountCycle_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖equalDiscountCycle (n := n) lam‖ ≤ lam := by
  refine norm_discountedSuccessor_le hlam (fun _ => hlam)
    (fun i j => cycleRow_nonneg i j) (fun i => ?_)
  rw [cycleRow_sum]
  simp

/-- Iterating a homogeneous cycle equation preserves the value. -/
theorem fixed_iterate {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ i, w i = w (cycleSucc i)) (k : ℕ) (i : Fin n) :
    w i = w ((finRotate n)^[k] i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (h _)

theorem iterate_finRotate_zero {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)^[i.val] 0 = i := by
  have h := congrFun (finCycle_eq_finRotate_iterate (k := i)) 0
  simpa [finCycle] using h.symm

/-- At discount one, every homogeneous harmonic vector is constant. -/
theorem eq_const_of_cycle_fixed {n : ℕ} [NeZero n] {w : Fin n → ℝ}
    (h : ∀ i, w i = w (cycleSucc i)) (i : Fin n) : w i = w 0 := by
  have hi := fixed_iterate h i.val 0
  rw [iterate_finRotate_zero i] at hi
  exact hi.symm

/-- The kernel of `I - A`, with `A` the equally discounted directed cycle. -/
def harmonicSpace {n : ℕ} (lam : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (1 - equalDiscountCycle lam).mulVecLin

theorem mem_harmonicSpace_iff {n : ℕ} {lam : ℝ} {w : Fin n → ℝ} :
    w ∈ harmonicSpace lam ↔ w = equalDiscountCycle lam *ᵥ w := by
  simp [harmonicSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- A constant vector on the rooms. -/
def constantVec {n : ℕ} (c : ℝ) : Fin n → ℝ := fun _ => c

theorem constantVec_ne_zero {n : ℕ} [NeZero n] {c : ℝ} (hc : c ≠ 0) :
    constantVec (n := n) c ≠ 0 := by
  intro h
  have hi := congrFun h 0
  simp [constantVec] at hi
  exact hc hi

/-- The constant vector is an eigenvector with eigenvalue `lam`. -/
theorem equalDiscountCycle_mulVec_constantVec {n : ℕ} (lam c : ℝ) :
    equalDiscountCycle (n := n) lam *ᵥ constantVec (n := n) c =
      lam • constantVec (n := n) c := by
  rw [equalDiscountCycle_mulVec]
  funext i
  simp [constantVec]

theorem eq_zero_of_cycle_fixed_of_lt_one {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) {w : Fin n → ℝ}
    (hw : w = equalDiscountCycle lam *ᵥ w) : w = 0 := by
  exact eq_zero_of_eq_mulVec_of_norm_lt_one
    (A := equalDiscountCycle (n := n) lam)
    (lt_of_le_of_lt (norm_equalDiscountCycle_le hlam) hlam1) hw

theorem harmonicSpace_eq_bot_of_lt_one {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    harmonicSpace (n := n) lam = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  exact eq_zero_of_cycle_fixed_of_lt_one hlam hlam1 (mem_harmonicSpace_iff.mp hw)

theorem constantVec_mem_harmonicSpace_one {n : ℕ} (c : ℝ) :
    constantVec (n := n) c ∈ harmonicSpace (n := n) 1 := by
  rw [mem_harmonicSpace_iff, equalDiscountCycle_mulVec]
  funext i
  simp [constantVec]

/-- At discount one the harmonic space is precisely the constant line. -/
theorem harmonicSpace_one_eq_span {n : ℕ} [NeZero n] :
    harmonicSpace (n := n) 1 = Submodule.span ℝ {constantVec (n := n) 1} := by
  apply le_antisymm
  · intro w hw
    rw [mem_harmonicSpace_iff] at hw
    have hstep : ∀ i, w i = w (cycleSucc i) := by
      intro i
      have hi := congrFun hw i
      rw [equalDiscountCycle_mulVec] at hi
      simpa using hi
    rw [Submodule.mem_span_singleton]
    refine ⟨w 0, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, constantVec, mul_one]
    exact (eq_const_of_cycle_fixed hstep i).symm
  · intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hc : c • constantVec (n := n) 1 = constantVec (n := n) c := by
      funext i
      simp [constantVec]
    rw [hc]
    exact constantVec_mem_harmonicSpace_one c

theorem finrank_harmonicSpace_one {n : ℕ} [NeZero n] :
    Module.finrank ℝ (harmonicSpace (n := n) 1) = 1 := by
  rw [harmonicSpace_one_eq_span]
  exact finrank_span_singleton (constantVec_ne_zero (by norm_num : (1 : ℝ) ≠ 0))

theorem finrank_harmonicSpace_eq_zero_of_lt_one {n : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    Module.finrank ℝ (harmonicSpace (n := n) lam) = 0 := by
  rw [harmonicSpace_eq_bot_of_lt_one hlam hlam1]
  simp

/-- The alternating vector on four rooms. -/
def alternating4 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The alternating vector on six rooms. -/
def alternating6 : Fin 6 → ℝ := ![1, -1, 1, -1, 1, -1]

theorem equalDiscountCycle_mulVec_alternating4 (lam : ℝ) :
    equalDiscountCycle (n := 4) lam *ᵥ alternating4 = (-lam) • alternating4 := by
  rw [equalDiscountCycle_mulVec]
  funext i
  fin_cases i <;> norm_num [alternating4, cycleSucc, finRotate_apply] <;> ring

theorem equalDiscountCycle_mulVec_alternating6 (lam : ℝ) :
    equalDiscountCycle (n := 6) lam *ᵥ alternating6 = (-lam) • alternating6 := by
  rw [equalDiscountCycle_mulVec]
  funext i
  fin_cases i <;> norm_num [alternating6, cycleSucc, finRotate_apply] <;> ring

/-- Numeric eigencheck on the three-room cycle. -/
theorem cycle3_numeric_eigen :
    equalDiscountCycle (n := 3) (1 / 2) *ᵥ constantVec (n := 3) 2 =
      (1 / 2 : ℝ) • constantVec (n := 3) 2 := by
  exact equalDiscountCycle_mulVec_constantVec (n := 3) (1 / 2) 2

/-- Numeric eigencheck on the four-room cycle. -/
theorem cycle4_numeric_eigen :
    equalDiscountCycle (n := 4) (1 / 2) *ᵥ constantVec (n := 4) 2 =
      (1 / 2 : ℝ) • constantVec (n := 4) 2 := by
  exact equalDiscountCycle_mulVec_constantVec (n := 4) (1 / 2) 2

/-- Numeric eigencheck on the five-room cycle. -/
theorem cycle5_numeric_eigen :
    equalDiscountCycle (n := 5) (1 / 2) *ᵥ constantVec (n := 5) 2 =
      (1 / 2 : ℝ) • constantVec (n := 5) 2 := by
  exact equalDiscountCycle_mulVec_constantVec (n := 5) (1 / 2) 2

/-- Numeric eigencheck on the six-room cycle. -/
theorem cycle6_numeric_eigen :
    equalDiscountCycle (n := 6) (1 / 2) *ᵥ constantVec (n := 6) 2 =
      (1 / 2 : ℝ) • constantVec (n := 6) 2 := by
  exact equalDiscountCycle_mulVec_constantVec (n := 6) (1 / 2) 2

/-- A rational strictly discounted example has only the zero harmonic vector. -/
theorem cycle3_rational_unique :
    Module.finrank ℝ (harmonicSpace (n := 3) (1 / 2)) = 0 := by
  apply finrank_harmonicSpace_eq_zero_of_lt_one <;> norm_num

/-- At discount one the three-room cycle has a one-dimensional harmonic line. -/
theorem cycle3_rational_nonunique :
    Module.finrank ℝ (harmonicSpace (n := 3) 1) = 1 := by
  exact finrank_harmonicSpace_one

end

end SafeAgents.OpenHier.CirculantSpectralM7

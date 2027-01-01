import Trial.Rules.EndlessWeightedCyclicDiscountAsymptotics
import Trial.Rules.EndlessWeightedCyclicResolventStability
import Mathlib

/-!
# Discount limits and quantitative resolvent continuity

The scalar discount is the operator `r • A`.  In addition to the finite Taylor
polynomials in `EndlessWeightedCyclicDiscountAsymptotics`, this file proves a
two-sided Lipschitz estimate for the resolvent value, continuity at unit
discount under a strict norm bound, and explicit regular and singular cycles.
-/

namespace SafeAgents.OpenHier.DiscountLimit.M10

open Filter Topology Function Set
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.WeightedCyclicResolventStability
open SafeAgents.OpenHier.DiscountAsymptotics.M9
open scoped Matrix Matrix.Norms.Operator BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The next Taylor coefficient is exactly `r^N • (A^N *ᵥ b)`. -/
theorem taylorPartial_succ (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (N : ℕ) :
    taylorPartial r A b (N + 1) =
      taylorPartial r A b N + (r ^ N) • (A ^ N *ᵥ b) := by
  simp only [taylorPartial, Finset.sum_range_succ]

/-- A two-sided quantitative disturbance bound for scalar discounts.  Both
discounts are in the Neumann radius; no commutativity assumption is needed. -/
theorem norm_discountValue_sub_discountValue_le
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {r s : ℝ}
    (hr : |r| * ‖A‖ < 1) (hs : |s| * ‖A‖ < 1) :
    ‖discountValue r A b - discountValue s A b‖ ≤
      |r - s| * ‖A‖ * ‖b‖ /
        ((1 - |r| * ‖A‖) * (1 - |s| * ‖A‖)) := by
  have hr' : ‖r • A‖ < 1 := by
    simpa only [norm_smul, Real.norm_eq_abs] using hr
  have hs' : ‖s • A‖ < 1 := by
    simpa only [norm_smul, Real.norm_eq_abs] using hs
  have hwr : DiscountedHarmonic (r • A) b (discountValue r A b) :=
    discountedHarmonic_fundamentalMatrix hr' b
  have hws : DiscountedHarmonic (s • A) b (discountValue s A b) :=
    discountedHarmonic_fundamentalMatrix hs' b
  have h := norm_sub_discountedHarmonic_le hs' hws hwr
  rw [sub_self, norm_zero, zero_add] at h
  have hnormr : ‖discountValue r A b‖ ≤ ‖b‖ / (1 - |r| * ‖A‖) := by
    simpa only [discountValue, norm_smul, Real.norm_eq_abs] using
      (norm_le_div_one_sub_norm_of_discountedHarmonic hr' hwr)
  have hdist : ‖s • A - r • A‖ = |s - r| * ‖A‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [hdist] at h
  have hs'' : 1 - ‖s • A‖ = 1 - |s| * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [hs''] at h
  rw [norm_sub_rev]
  calc
    ‖discountValue s A b - discountValue r A b‖ ≤
        |s - r| * ‖A‖ * ‖discountValue r A b‖ / (1 - |s| * ‖A‖) := h
    _ ≤ (|s - r| * ‖A‖ * (‖b‖ / (1 - |r| * ‖A‖))) /
        (1 - |s| * ‖A‖) := by
      apply div_le_div_of_nonneg_right _ (sub_pos.mpr hs).le
      exact mul_le_mul_of_nonneg_left hnormr
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = |r - s| * ‖A‖ * ‖b‖ /
        ((1 - |r| * ‖A‖) * (1 - |s| * ‖A‖)) := by
      rw [abs_sub_comm r s]
      have hr0 : 1 - |r| * ‖A‖ ≠ 0 := ne_of_gt (sub_pos.mpr hr)
      have hs0 : 1 - |s| * ‖A‖ ≠ 0 := ne_of_gt (sub_pos.mpr hs)
      field_simp [hr0, hs0]

/-- On the left unit neighbourhood, the denominator is bounded below by
`1 - ‖A‖`, yielding an explicit first-order rate at unit discount. -/
theorem norm_discountValue_sub_one_le_of_abs_le_one
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {r : ℝ}
    (hA : ‖A‖ < 1) (hr : |r| ≤ 1) :
    ‖discountValue r A b - discountValue 1 A b‖ ≤
      |r - 1| * ‖A‖ * ‖b‖ / (1 - ‖A‖) ^ 2 := by
  have hr' : |r| * ‖A‖ < 1 := by
    calc
      |r| * ‖A‖ ≤ 1 * ‖A‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg A)
      _ < 1 := by simpa using hA
  have hone : |(1 : ℝ)| * ‖A‖ < 1 := by simpa using hA
  have h := norm_discountValue_sub_discountValue_le (b := b) hr' hone
  have hfactor : 1 - ‖A‖ ≤ 1 - |r| * ‖A‖ := by
    have hmul : |r| * ‖A‖ ≤ ‖A‖ := by
      simpa using mul_le_mul_of_nonneg_right hr (norm_nonneg A)
    linarith
  have hpos : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have hprod : (1 - ‖A‖) ^ 2 ≤
      (1 - |r| * ‖A‖) * (1 - |(1 : ℝ)| * ‖A‖) := by
    norm_num only [abs_one, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hfactor hpos.le]
  apply h.trans
  apply div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (pow_pos hpos 2)
  exact hprod

/-- If `A` is a strict contraction, its fundamental-matrix value is continuous
at unit discount.  In particular, the unit-discount resolvent is regular. -/
theorem tendsto_discountValue_one {A : Matrix ι ι ℝ} (hA : ‖A‖ < 1)
    (b : ι → ℝ) :
    Tendsto (fun r => discountValue r A b) (𝓝 1) (𝓝 (discountValue 1 A b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun r =>
    |r - 1| * ‖A‖ * ‖b‖ /
      ((1 - |r| * ‖A‖) * (1 - |(1 : ℝ)| * ‖A‖))
  have hevent : ∀ᶠ r in 𝓝 (1 : ℝ), |r| * ‖A‖ < 1 := by
    have hcont : ContinuousAt (fun r : ℝ => |r| * ‖A‖) 1 := by fun_prop
    have hconst : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 1 := continuousAt_const
    exact hcont.eventually_lt hconst (by simpa using hA)
  have hg : Tendsto g (𝓝 1) (𝓝 0) := by
    have hnum : Tendsto (fun r : ℝ => |r - 1| * ‖A‖ * ‖b‖)
        (𝓝 1) (𝓝 0) := by
      have habs : Tendsto (fun r : ℝ => |r - 1|) (𝓝 1) (𝓝 0) := by
        have h : ContinuousAt (fun r : ℝ => |r - 1|) 1 := by fun_prop
        change Tendsto (fun r : ℝ => |r - 1|) (𝓝 1) (𝓝 |(1 : ℝ) - 1|) at h
        norm_num at h
        exact h
      simpa using (habs.mul_const ‖A‖).mul_const ‖b‖
    have hden : Tendsto
        (fun r : ℝ => (1 - |r| * ‖A‖) * (1 - |(1 : ℝ)| * ‖A‖))
        (𝓝 1) (𝓝 ((1 - ‖A‖) * (1 - ‖A‖))) := by
      have h : ContinuousAt
          (fun r : ℝ => (1 - |r| * ‖A‖) * (1 - |(1 : ℝ)| * ‖A‖)) 1 := by
        fun_prop
      change Tendsto _ (𝓝 1) (𝓝 ((1 - |(1 : ℝ)| * ‖A‖) *
        (1 - |(1 : ℝ)| * ‖A‖))) at h
      norm_num at h
      simpa only [abs_one, one_mul] using h
    have hne : (1 - ‖A‖) * (1 - ‖A‖) ≠ 0 := by
      positivity
    have hdiv := hnum.div hden hne
    norm_num at hdiv ⊢
    change Tendsto (fun r : ℝ => |r - 1| * ‖A‖ * ‖b‖ /
      ((1 - |r| * ‖A‖) * (1 - ‖A‖))) (𝓝 1) (𝓝 0) at hdiv
    simpa only [g, abs_one, one_mul] using hdiv
  apply squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hg
  filter_upwards [hevent] with r hr
  have hone : |(1 : ℝ)| * ‖A‖ < 1 := by simpa using hA
  simpa only [g] using norm_discountValue_sub_discountValue_le hr hone

/-- A strict contraction has no nonzero homogeneous harmonic vector at unit
discount. -/
theorem eq_zero_of_discountedHarmonic_zero {A : Matrix ι ι ℝ} {w : ι → ℝ}
    (hA : ‖A‖ < 1) (hw : DiscountedHarmonic A 0 w) : w = 0 := by
  have h := (discountedHarmonic_iff_eq_fundamentalMatrix hA).1 hw
  simpa using h

/-! ### A regular two-room cycle -/

/-- A two-cycle with every successor weight discounted by `1/2`. -/
def regularTwoA : Matrix (Fin 2) (Fin 2) ℝ :=
  discountedSuccessor (fun _ => (1 / 2 : ℝ)) twoCycleP

@[simp] theorem regularTwoA_apply (i j : Fin 2) :
    regularTwoA i j = (1 / 2 : ℝ) * twoCycleP i j := by
  simp [regularTwoA]

/-- A nonconstant source for the regular two-room example. -/
def regularTwoSource : Fin 2 → ℝ := ![1, 3]

/-- The explicit resolvent value, valid away from `r = ±2`. -/
def regularTwoValue (r : ℝ) : Fin 2 → ℝ :=
  ![(4 + 6 * r) / (4 - r ^ 2), (12 + 2 * r) / (4 - r ^ 2)]

theorem norm_regularTwoA_le : ‖regularTwoA‖ ≤ 1 / 2 := by
  unfold regularTwoA
  apply norm_discountedSuccessor_le (K := 1 / 2) (by norm_num)
  · intro i
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoCycleP]
  · intro i
    fin_cases i <;> norm_num [twoCycleP, Fin.sum_univ_two]

theorem norm_regularTwoA_lt_one : ‖regularTwoA‖ < 1 :=
  norm_regularTwoA_le.trans_lt (by norm_num)

/-- The rational formula solves the repository's discounted harmonic equation. -/
theorem regularTwoValue_discountedHarmonic {r : ℝ} (hr : 4 - r ^ 2 ≠ 0) :
    DiscountedHarmonic (r • regularTwoA) regularTwoSource (regularTwoValue r) := by
  rw [discountedHarmonic_iff_eq_add]
  funext i
  fin_cases i <;>
    simp [regularTwoValue, regularTwoSource, regularTwoA_apply, twoCycleP,
      discountedSuccessor_apply, Matrix.smul_mulVec, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two] <;>
    field_simp [hr] <;> ring

/-- On `0 ≤ r < 2`, the explicit formula is the fundamental-matrix value. -/
theorem discountValue_regularTwo_eq {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    discountValue r regularTwoA regularTwoSource = regularTwoValue r := by
  have hnorm : ‖r • regularTwoA‖ < 1 := by
    calc
      ‖r • regularTwoA‖ = r * ‖regularTwoA‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
      _ ≤ r * (1 / 2) :=
        mul_le_mul_of_nonneg_left norm_regularTwoA_le hr0
      _ < 1 := by linarith
  have hpos : 0 < (2 - r) * (2 + r) :=
    mul_pos (by linarith) (by linarith)
  have hr : 4 - r ^ 2 ≠ 0 := by nlinarith
  unfold discountValue
  exact (eq_fundamentalMatrix_mulVec_of_discountedHarmonic hnorm
    (regularTwoValue_discountedHarmonic hr)).symm

@[simp] theorem regularTwoValue_zero : regularTwoValue 0 = regularTwoSource := by
  funext i
  fin_cases i <;> norm_num [regularTwoValue, regularTwoSource]

theorem regularTwoValue_half : regularTwoValue (1 / 2) = ![28 / 15, 52 / 15] := by
  funext i
  fin_cases i <;> norm_num [regularTwoValue]

theorem regularTwoValue_one : regularTwoValue 1 = ![10 / 3, 14 / 3] := by
  funext i
  fin_cases i <;> norm_num [regularTwoValue]

@[simp] theorem discountValue_regularTwo_zero :
    discountValue 0 regularTwoA regularTwoSource = ![1, 3] := by
  rw [discountValue_regularTwo_eq (by norm_num) (by norm_num)]
  exact regularTwoValue_zero

theorem discountValue_regularTwo_half :
    discountValue (1 / 2) regularTwoA regularTwoSource = ![28 / 15, 52 / 15] := by
  rw [discountValue_regularTwo_eq (by norm_num) (by norm_num)]
  exact regularTwoValue_half

theorem discountValue_regularTwo_one :
    discountValue 1 regularTwoA regularTwoSource = ![10 / 3, 14 / 3] := by
  rw [discountValue_regularTwo_eq (by norm_num) (by norm_num)]
  exact regularTwoValue_one

/-- The regular two-room values converge to their explicit unit-discount value. -/
theorem tendsto_discountValue_regularTwo_one :
    Tendsto (fun r => discountValue r regularTwoA regularTwoSource) (𝓝 1)
      (𝓝 ![10 / 3, 14 / 3]) := by
  rw [← discountValue_regularTwo_one]
  exact tendsto_discountValue_one norm_regularTwoA_lt_one regularTwoSource

/-- Unit discount is nonsingular for this example: its only homogeneous
harmonic vector is zero. -/
theorem regularTwo_homogeneous_eq_zero {w : Fin 2 → ℝ}
    (hw : DiscountedHarmonic regularTwoA 0 w) : w = 0 :=
  eq_zero_of_discountedHarmonic_zero norm_regularTwoA_lt_one hw

end

end SafeAgents.OpenHier.DiscountLimit.M10

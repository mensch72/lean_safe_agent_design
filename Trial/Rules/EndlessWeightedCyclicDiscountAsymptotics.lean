import Trial.Rules.EndlessWeightedCyclicOperator
import Mathlib

/-!
# Finite discount expansions for weighted cyclic operators

This module isolates the finite Neumann polynomials underlying the fundamental
matrix of `WeightedCyclicOperator`.  The algebraic truncation identity needs no
contraction hypothesis; operator-norm bounds supply quantitative remainders.
-/

namespace SafeAgents.OpenHier.DiscountAsymptotics.M9

open Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicOperator
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-`N` Neumann polynomial `I + A + ... + A^(N-1)`. -/
def neumannPartial (A : Matrix ι ι ℝ) (N : ℕ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range N, A ^ k

@[simp] theorem neumannPartial_zero (A : Matrix ι ι ℝ) :
    neumannPartial A 0 = 0 := by
  simp [neumannPartial]

theorem neumannPartial_succ (A : Matrix ι ι ℝ) (N : ℕ) :
    neumannPartial A (N + 1) = neumannPartial A N + A ^ N := by
  simp only [neumannPartial, Finset.sum_range_succ]

/-- The finite geometric identity on the left, valid for noncommutative matrices. -/
theorem one_sub_mul_neumannPartial (A : Matrix ι ι ℝ) (N : ℕ) :
    (1 - A) * neumannPartial A N = 1 - A ^ N := by
  have h := mul_geom_sum A N
  unfold neumannPartial
  calc
    (1 - A) * ∑ k ∈ Finset.range N, A ^ k =
        -((A - 1) * ∑ k ∈ Finset.range N, A ^ k) := by noncomm_ring
    _ = -(A ^ N - 1) := by rw [h]
    _ = 1 - A ^ N := by noncomm_ring

/-- The finite geometric identity on the right. -/
theorem neumannPartial_mul_one_sub (A : Matrix ι ι ℝ) (N : ℕ) :
    neumannPartial A N * (1 - A) = 1 - A ^ N := by
  have h := geom_sum_mul A N
  unfold neumannPartial
  calc
    (∑ k ∈ Finset.range N, A ^ k) * (1 - A) =
        -((∑ k ∈ Finset.range N, A ^ k) * (A - 1)) := by noncomm_ring
    _ = -(A ^ N - 1) := by rw [h]
    _ = 1 - A ^ N := by noncomm_ring

/-- Every discounted harmonic vector has an exact finite Neumann expansion.
The last term is the unexpanded remainder. -/
theorem eq_neumannPartial_mulVec_add_pow_mulVec
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hw : DiscountedHarmonic A b w) (N : ℕ) :
    w = neumannPartial A N *ᵥ b + A ^ N *ᵥ w := by
  rw [discountedHarmonic_iff_eq_add] at hw
  induction N with
  | zero => simp
  | succ N ih =>
      calc
        w = neumannPartial A N *ᵥ b + A ^ N *ᵥ w := ih
        _ = neumannPartial A N *ᵥ b + A ^ N *ᵥ (b + A *ᵥ w) :=
          congrArg (fun x : ι → ℝ => neumannPartial A N *ᵥ b + A ^ N *ᵥ x) hw
        _ = (neumannPartial A N + A ^ N) *ᵥ b + A ^ (N + 1) *ᵥ w := by
          simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
            pow_succ]
          abel
        _ = neumannPartial A (N + 1) *ᵥ b + A ^ (N + 1) *ᵥ w := by
          rw [neumannPartial_succ]

/-- The exact remainder after `N` Neumann terms. -/
theorem sub_neumannPartial_mulVec_eq_pow_mulVec
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hw : DiscountedHarmonic A b w) (N : ℕ) :
    w - neumannPartial A N *ᵥ b = A ^ N *ᵥ w := by
  calc
    w - neumannPartial A N *ᵥ b =
        (neumannPartial A N *ᵥ b + A ^ N *ᵥ w) - neumannPartial A N *ᵥ b :=
      congrArg (fun x : ι → ℝ => x - neumannPartial A N *ᵥ b)
        (eq_neumannPartial_mulVec_add_pow_mulVec hw N)
    _ = A ^ N *ᵥ w := by abel

/-- A norm estimate for the exact Neumann remainder. -/
theorem norm_sub_neumannPartial_mulVec_le
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hw : DiscountedHarmonic A b w) (N : ℕ) :
    ‖w - neumannPartial A N *ᵥ b‖ ≤ ‖A‖ ^ N * ‖w‖ := by
  cases N with
  | zero => simp
  | succ N =>
      rw [sub_neumannPartial_mulVec_eq_pow_mulVec hw (N + 1)]
      exact (Matrix.linfty_opNorm_mulVec (A ^ (N + 1)) w).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' A (Nat.succ_pos N)) (norm_nonneg w))

/-- The source norm controls every discounted harmonic value. -/
theorem norm_le_div_one_sub_norm_of_discountedHarmonic
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hA : ‖A‖ < 1) (hw : DiscountedHarmonic A b w) :
    ‖w‖ ≤ ‖b‖ / (1 - ‖A‖) := by
  rw [discountedHarmonic_iff_eq_add] at hw
  have hnorm : ‖w‖ ≤ ‖A‖ * ‖w‖ + ‖b‖ := by
    calc
      ‖w‖ = ‖b + A *ᵥ w‖ := congrArg norm hw
      _ ≤ ‖b‖ + ‖A *ᵥ w‖ := norm_add_le _ _
      _ ≤ ‖b‖ + ‖A‖ * ‖w‖ :=
        add_le_add le_rfl (Matrix.linfty_opNorm_mulVec A w)
      _ = ‖A‖ * ‖w‖ + ‖b‖ := by ring
  apply (le_div_iff₀ (sub_pos.mpr hA)).2
  nlinarith

/-- A quantitative finite Neumann remainder bound solely in terms of the source. -/
theorem norm_sub_neumannPartial_mulVec_le_div
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hA : ‖A‖ < 1) (hw : DiscountedHarmonic A b w) (N : ℕ) :
    ‖w - neumannPartial A N *ᵥ b‖ ≤
      (‖A‖ ^ N * ‖b‖) / (1 - ‖A‖) := by
  calc
    ‖w - neumannPartial A N *ᵥ b‖ ≤ ‖A‖ ^ N * ‖w‖ :=
      norm_sub_neumannPartial_mulVec_le hw N
    _ ≤ ‖A‖ ^ N * (‖b‖ / (1 - ‖A‖)) :=
      mul_le_mul_of_nonneg_left (norm_le_div_one_sub_norm_of_discountedHarmonic hA hw)
        (pow_nonneg (norm_nonneg A) N)
    _ = (‖A‖ ^ N * ‖b‖) / (1 - ‖A‖) := by ring

/-- The finite Taylor polynomial in a scalar discount `r`.  Its `k`-th
coefficient is `A^k *ᵥ b`. -/
def taylorPartial (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (N : ℕ) : ι → ℝ :=
  ∑ k ∈ Finset.range N, (r ^ k) • (A ^ k *ᵥ b)

@[simp] theorem taylorPartial_zero (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    taylorPartial r A b 0 = 0 := by
  simp [taylorPartial]

@[simp] theorem taylorPartial_one (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    taylorPartial r A b 1 = b := by
  simp [taylorPartial, Finset.sum_range_succ]

theorem taylorPartial_eq_neumannPartial_smul
    (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) (N : ℕ) :
    taylorPartial r A b N = neumannPartial (r • A) N *ᵥ b := by
  unfold taylorPartial neumannPartial
  rw [Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow, Matrix.smul_mulVec]

/-- Exact scalar-discount Taylor expansion with its remainder in unscaled form. -/
theorem eq_taylorPartial_add_pow_smul_mulVec
    {A : Matrix ι ι ℝ} {b w : ι → ℝ} {r : ℝ}
    (hw : DiscountedHarmonic (r • A) b w) (N : ℕ) :
    w = taylorPartial r A b N + (r ^ N) • (A ^ N *ᵥ w) := by
  simpa only [taylorPartial_eq_neumannPartial_smul, smul_pow,
    Matrix.smul_mulVec] using eq_neumannPartial_mulVec_add_pow_mulVec hw N

/-- The fundamental-matrix value associated with scalar discount `r`. -/
def discountValue (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) : ι → ℝ :=
  fundamentalMatrix (r • A) *ᵥ b

/-- Quantitative Taylor remainder for the fundamental-matrix value. -/
theorem norm_discountValue_sub_taylorPartial_le
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {r : ℝ}
    (hr : |r| * ‖A‖ < 1) (N : ℕ) :
    ‖discountValue r A b - taylorPartial r A b N‖ ≤
      ((|r| * ‖A‖) ^ N * ‖b‖) / (1 - |r| * ‖A‖) := by
  have hnorm : ‖r • A‖ < 1 := by
    simpa only [norm_smul, Real.norm_eq_abs] using hr
  have hw : DiscountedHarmonic (r • A) b (discountValue r A b) := by
    exact discountedHarmonic_fundamentalMatrix hnorm b
  simpa only [discountValue, taylorPartial_eq_neumannPartial_smul, norm_smul,
    Real.norm_eq_abs] using norm_sub_neumannPartial_mulVec_le_div hnorm hw N

/-- Under a strict contraction, the finite Neumann polynomials converge to the
unique discounted harmonic value. -/
theorem tendsto_neumannPartial_mulVec
    {A : Matrix ι ι ℝ} {b w : ι → ℝ}
    (hA : ‖A‖ < 1) (hw : DiscountedHarmonic A b w) :
    Tendsto (fun N => neumannPartial A N *ᵥ b) atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun N : ℕ => ‖A‖ ^ N * ‖w‖) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA).mul_const ‖w‖
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hpow
  rw [norm_sub_rev]
  exact norm_sub_neumannPartial_mulVec_le hw N

/-- The first-order error at zero discount. -/
theorem norm_discountValue_sub_source_le
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {r : ℝ}
    (hr : |r| * ‖A‖ < 1) :
    ‖discountValue r A b - b‖ ≤
      (|r| * ‖A‖ * ‖b‖) / (1 - |r| * ‖A‖) := by
  simpa using norm_discountValue_sub_taylorPartial_le (b := b) hr 1

@[simp] theorem taylorPartial_two (r : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    taylorPartial r A b 2 = b + r • (A *ᵥ b) := by
  norm_num [taylorPartial, Finset.sum_range_succ]

/-- The second-order Taylor remainder at zero discount. -/
theorem norm_discountValue_sub_source_sub_smul_le
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {r : ℝ}
    (hr : |r| * ‖A‖ < 1) :
    ‖discountValue r A b - b - r • (A *ᵥ b)‖ ≤
      ((|r| * ‖A‖) ^ 2 * ‖b‖) / (1 - |r| * ‖A‖) := by
  simpa only [taylorPartial_two, sub_add_eq_sub_sub] using
    norm_discountValue_sub_taylorPartial_le (b := b) hr 2

/-- The fundamental-matrix value is continuous at zero discount, with value
the un-discounted source. -/
theorem tendsto_discountValue_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    Tendsto (fun r => discountValue r A b) (𝓝 0) (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun r =>
    (|r| * ‖A‖ * ‖b‖) / (1 - |r| * ‖A‖)
  have hcont : ContinuousAt (fun r : ℝ => |r| * ‖A‖) 0 := by fun_prop
  have hconst : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 := continuousAt_const
  have hevent : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * ‖A‖ < 1 :=
    hcont.eventually_lt hconst (by norm_num)
  have hgcont : ContinuousAt g 0 := by
    dsimp [g]
    fun_prop (disch := norm_num)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    change Tendsto g (𝓝 0) (𝓝 (g 0)) at hgcont
    have hg0 : g 0 = 0 := by norm_num [g]
    rwa [hg0] at hgcont
  apply squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) (?_ ) hg
  filter_upwards [hevent] with r hr
  simpa [g] using norm_discountValue_sub_source_le (A := A) (b := b) hr

/-! ### An explicit two-cycle and its singular cycle average -/

/-- The deterministic two-room successor row matrix. -/
def twoCycleP : Fin 2 → Fin 2 → ℝ := !![0, 1; 1, 0]

/-- The same successor matrix through the repository's discounted-successor
constructor, with unit row discounts. -/
def twoCycleA : Matrix (Fin 2) (Fin 2) ℝ :=
  discountedSuccessor (fun _ => 1) twoCycleP

@[simp] theorem twoCycleA_apply (i j : Fin 2) :
    twoCycleA i j = twoCycleP i j := by
  simp [twoCycleA]

/-- A nonconstant source used to make the cycle average visible. -/
def twoCycleSource : Fin 2 → ℝ := ![1, 3]

/-- The normalized source vanishes at unit discount. -/
def normalizedTwoCycleSource (r : ℝ) : Fin 2 → ℝ :=
  (1 - r) • twoCycleSource

/-- The explicit normalized two-cycle resolvent value. -/
def twoCycleValue (r : ℝ) : Fin 2 → ℝ :=
  ![(1 + 3 * r) / (1 + r), (3 + r) / (1 + r)]

/-- The arithmetic mean around the two-cycle. -/
def twoCycleAverage : ℝ := (twoCycleSource 0 + twoCycleSource 1) / 2

theorem twoCycleAverage_eq_two : twoCycleAverage = 2 := by
  norm_num [twoCycleAverage, twoCycleSource]

@[simp] theorem twoCycleValue_zero : twoCycleValue 0 = twoCycleSource := by
  funext i
  fin_cases i <;> norm_num [twoCycleValue, twoCycleSource]

theorem twoCycleValue_half : twoCycleValue (1 / 2) = ![5 / 3, 7 / 3] := by
  funext i
  fin_cases i <;> norm_num [twoCycleValue]

theorem twoCycleValue_one : twoCycleValue 1 = fun _ => twoCycleAverage := by
  funext i
  fin_cases i <;> norm_num [twoCycleValue, twoCycleAverage, twoCycleSource]

/-- The explicit formula solves the repository's discounted harmonic equation
whenever its denominator is nonzero. -/
theorem twoCycleValue_discountedHarmonic {r : ℝ} (hr : r ≠ -1) :
    DiscountedHarmonic (r • twoCycleA) (normalizedTwoCycleSource r)
      (twoCycleValue r) := by
  have hr' : 1 + r ≠ 0 := by
    intro h
    apply hr
    linarith
  rw [discountedHarmonic_iff_eq_add]
  funext i
  fin_cases i <;>
    simp [twoCycleValue, normalizedTwoCycleSource, twoCycleSource, twoCycleP,
      Matrix.smul_mulVec, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] <;>
    field_simp [hr'] <;> ring

/-- The first two Taylor coefficients for the fixed source are `(1,3)` and
`(3,1)`. -/
theorem twoCycle_taylorPartial_two (r : ℝ) :
    taylorPartial r twoCycleA twoCycleSource 2 = ![1 + 3 * r, 3 + r] := by
  rw [taylorPartial_two]
  funext i
  fin_cases i <;>
    simp [twoCycleSource, twoCycleP, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two] <;> ring

/-- At unit discount the homogeneous two-cycle harmonic vectors are exactly
the constants; this is the singular fixed-point equation. -/
theorem discountedHarmonic_twoCycle_iff_exists_const {w : Fin 2 → ℝ} :
    DiscountedHarmonic twoCycleA 0 w ↔ ∃ c : ℝ, w = fun _ => c := by
  constructor
  · intro h
    rw [discountedHarmonic_iff_eq_add] at h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [twoCycleP, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h₀ h₁
    refine ⟨w 0, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h₁
  · rintro ⟨c, rfl⟩
    rw [discountedHarmonic_iff_eq_add]
    funext i
    fin_cases i <;>
      simp [twoCycleP, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]

/-- The explicit singular value is the second Taylor polynomial divided by
`1 + r`. -/
theorem twoCycleValue_eq_inv_smul_taylorPartial_two {r : ℝ} (hr : r ≠ -1) :
    twoCycleValue r = (1 + r)⁻¹ • taylorPartial r twoCycleA twoCycleSource 2 := by
  have hr' : 1 + r ≠ 0 := by
    intro h
    apply hr
    linarith
  rw [twoCycle_taylorPartial_two]
  funext i
  fin_cases i <;>
    simp [twoCycleValue] <;> field_simp [hr'] <;> ring

/-- As the discount approaches one, both room values approach the source's
cycle average. -/
theorem tendsto_twoCycleValue_one :
    Tendsto twoCycleValue (𝓝 1) (𝓝 (fun _ : Fin 2 => twoCycleAverage)) := by
  rw [tendsto_pi_nhds]
  intro i
  have h₀ : ContinuousAt (fun r : ℝ => (1 + 3 * r) / (1 + r)) 1 := by
    fun_prop (disch := norm_num)
  have h₁ : ContinuousAt (fun r : ℝ => (3 + r) / (1 + r)) 1 := by
    fun_prop (disch := norm_num)
  fin_cases i
  · change Tendsto (fun r : ℝ => (1 + 3 * r) / (1 + r)) (𝓝 1)
      (𝓝 twoCycleAverage)
    change Tendsto (fun r : ℝ => (1 + 3 * r) / (1 + r)) (𝓝 1)
      (𝓝 ((1 + 3 * (1 : ℝ)) / (1 + 1))) at h₀
    norm_num [twoCycleAverage, twoCycleSource] at h₀ ⊢
    exact h₀
  · change Tendsto (fun r : ℝ => (3 + r) / (1 + r)) (𝓝 1)
      (𝓝 twoCycleAverage)
    change Tendsto (fun r : ℝ => (3 + r) / (1 + r)) (𝓝 1)
      (𝓝 ((3 + (1 : ℝ)) / (1 + 1))) at h₁
    norm_num [twoCycleAverage, twoCycleSource] at h₁ ⊢
    exact h₁

/-- The singular limit is indeed a homogeneous harmonic vector. -/
theorem discountedHarmonic_twoCycle_average :
    DiscountedHarmonic twoCycleA 0 (fun _ : Fin 2 => twoCycleAverage) :=
  discountedHarmonic_twoCycle_iff_exists_const.2 ⟨twoCycleAverage, rfl⟩

end

end SafeAgents.OpenHier.DiscountAsymptotics.M9

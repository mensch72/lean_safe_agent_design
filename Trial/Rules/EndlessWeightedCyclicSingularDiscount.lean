import Trial.Rules.EndlessWeightedCyclicDiscountLimit
import Mathlib

/-!
# Singular discount limits with a stationary projection

If `P` is a projection onto the unit-discount harmonic line and `A - P` is a
strict contraction, the discounted resolvent splits into a pole at `r = 1` and
a regular transverse term. We prove the exact algebraic decomposition, its
normalized limit, and closed-form two-room examples (including the periodic
cycle, whose transverse operator is treated separately).
-/

namespace SafeAgents.OpenHier.SingularDiscount.M8

open Filter Topology Function Set
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.DiscountAsymptotics.M9
open SafeAgents.OpenHier.DiscountLimit.M10
open scoped Matrix Matrix.Norms.Operator BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant vector with every coordinate equal to `c`. -/
def constantVec (c : ℝ) : ι → ℝ := fun _ => c

/-- The rank-one matrix with every row equal to `π`. -/
def stationaryProjection (π : ι → ℝ) : Matrix ι ι ℝ := fun _ j => π j

/-- The transverse part after removing the stationary rank-one projection. -/
def transverse (A : Matrix ι ι ℝ) (π : ι → ℝ) : Matrix ι ι ℝ :=
  A - stationaryProjection π

/-- A uniform bound on absolute row sums bounds the `L∞` operator norm. -/
theorem norm_le_of_row_abs_sum_le {A : Matrix ι ι ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hrow : ∀ i, (∑ j, |A i j|) ≤ K) : ‖A‖ ≤ K := by
  rw [Matrix.linfty_opNorm_def]
  let K' : NNReal := ⟨K, hK⟩
  change _ ≤ (K' : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, K']
  exact hrow i

/-- Applying a stationary projection averages the source with weights `π`. -/
theorem stationaryProjection_mulVec (π b : ι → ℝ) :
    stationaryProjection π *ᵥ b = constantVec (π ⬝ᵥ b) := by
  funext i
  simp [stationaryProjection, constantVec, Matrix.mulVec_apply_eq_sum,
    dotProduct]

/-- Left multiplication by `A` preserves the stationary projection when all
row sums of `A` are one. -/
theorem mul_stationaryProjection_of_row_sum {A : Matrix ι ι ℝ} {π : ι → ℝ}
    (hrow : ∀ i, (∑ j, A i j) = 1) :
    A * stationaryProjection π = stationaryProjection π := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [stationaryProjection]
  rw [← Finset.sum_mul, hrow i, one_mul]

/-- Right multiplication by `A` preserves the stationary projection when `π`
is a stationary left vector. -/
theorem stationaryProjection_mul_of_vecMul {A : Matrix ι ι ℝ} {π : ι → ℝ}
    (hstat : π ᵥ* A = π) :
    stationaryProjection π * A = stationaryProjection π := by
  ext i j
  have hj := congrFun hstat j
  simpa [stationaryProjection, Matrix.mul_apply, Matrix.vecMul,
    dotProduct] using hj

/-- A normalized stationary vector gives an idempotent projection. -/
theorem stationaryProjection_mul_self {π : ι → ℝ}
    (hsum : (∑ i, π i) = 1) :
    stationaryProjection π * stationaryProjection π = stationaryProjection π := by
  apply mul_stationaryProjection_of_row_sum
  intro i
  exact hsum

/-- The two annihilation identities for the transverse operator. -/
theorem transverse_mul_projection {A P : Matrix ι ι ℝ}
    (hAP : A * P = P) (hPP : P * P = P) : (A - P) * P = 0 := by
  rw [sub_mul, hAP, hPP, sub_self]

theorem projection_mul_transverse {A P : Matrix ι ι ℝ}
    (hPA : P * A = P) (hPP : P * P = P) : P * (A - P) = 0 := by
  rw [mul_sub, hPA, hPP, sub_self]

/-- The fundamental matrix of the transverse operator preserves `P` on the
left. This is the algebraic reason that no transverse pole is hidden in the
rank-one term. -/
theorem projection_mul_fundamentalMatrix_transverse {A P : Matrix ι ι ℝ} {r : ℝ}
    (hPB : P * (A - P) = 0) (hr : ‖r • (A - P)‖ < 1) :
    P * fundamentalMatrix (r • (A - P)) = P := by
  let B := A - P
  let C := fundamentalMatrix (r • B)
  have hC : (1 - r • B) * C = 1 := one_sub_mul_fundamentalMatrix hr
  have hleft : P * (1 - r • B) = P := by
    rw [mul_sub, mul_one, Matrix.mul_smul]
    change P - r • (P * (A - P)) = P
    rw [hPB, smul_zero, sub_zero]
  calc
    P * C = P * (1 - r • B) * C := by rw [hleft]
    _ = P * ((1 - r • B) * C) := by rw [Matrix.mul_assoc]
    _ = P * 1 := by rw [hC]
    _ = P := mul_one P

/-- The transverse fundamental matrix annihilates the complementary projection
after multiplication by `P` on the left. -/
theorem projection_mul_fundamentalMatrix_transverse_mul_one_sub
    {A P : Matrix ι ι ℝ} {r : ℝ}
    (hPB : P * (A - P) = 0) (hPP : P * P = P)
    (hr : ‖r • (A - P)‖ < 1) :
    P * fundamentalMatrix (r • (A - P)) * (1 - P) = 0 := by
  rw [projection_mul_fundamentalMatrix_transverse hPB hr]
  rw [mul_sub, mul_one, hPP, sub_self]

/-- The explicit singular resolvent: a rank-one pole plus a regular transverse
resolvent on the complementary subspace. -/
def singularResolvent (r : ℝ) (A P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - r)⁻¹ • P + fundamentalMatrix (r • (A - P)) * (1 - P)

/-- The singular resolvent is a right inverse of `I - rA`. -/
theorem one_sub_smul_mul_singularResolvent {A P : Matrix ι ι ℝ} {r : ℝ}
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P)
    (hr1 : r ≠ 1) (hr : ‖r • (A - P)‖ < 1) :
    (1 - r • A) * singularResolvent r A P = 1 := by
  let B := A - P
  let C := fundamentalMatrix (r • B)
  have hPB : P * B = 0 := projection_mul_transverse hPA hPP
  have hC : (1 - r • B) * C = 1 := one_sub_mul_fundamentalMatrix hr
  have hPCproj : P * C * (1 - P) = 0 :=
    projection_mul_fundamentalMatrix_transverse_mul_one_sub hPB hPP hr
  have hAE : A = B + P := by
    dsimp [B]
    abel
  have hfactor : (1 - r • A) = (1 - r • B) - r • P := by
    rw [hAE, smul_add]
    abel
  have htrans : (1 - r • A) * C * (1 - P) = 1 - P := by
    calc
      (1 - r • A) * C * (1 - P) =
          (1 - r • B) * C * (1 - P) - (r • P) * C * (1 - P) := by
        rw [hfactor]
        noncomm_ring
      _ = (1 - r • B) * C * (1 - P) := by
        have hz : (r • P) * C * (1 - P) = 0 := by
          simp only [Matrix.smul_mul, hPCproj, smul_zero]
        rw [hz, sub_zero]
      _ = 1 * (1 - P) := by rw [hC]
      _ = 1 - P := one_mul _
  have hpole : (1 - r • A) * P = (1 - r) • P := by
    rw [sub_mul, one_mul, Matrix.smul_mul, hAP, sub_smul, one_smul]
  unfold singularResolvent
  rw [mul_add, Matrix.mul_smul, hpole, smul_smul]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  rw [inv_mul_cancel₀ hne, one_smul]
  rw [← Matrix.mul_assoc, htrans]
  abel

/-- The vector form of the singular resolvent solves the repository's
discounted harmonic equation. -/
theorem singularResolvent_mulVec_discountedHarmonic
    {A P : Matrix ι ι ℝ} {r : ℝ} (b : ι → ℝ)
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P)
    (hr1 : r ≠ 1) (hr : ‖r • (A - P)‖ < 1) :
    DiscountedHarmonic (r • A) b (singularResolvent r A P *ᵥ b) := by
  unfold DiscountedHarmonic
  rw [Matrix.mulVec_mulVec,
    one_sub_smul_mul_singularResolvent hAP hPA hPP hr1 hr,
    Matrix.one_mulVec]

/-- Expansion of the singular resolvent on a source vector. -/
theorem singularResolvent_mulVec {A P : Matrix ι ι ℝ} (r : ℝ) (b : ι → ℝ) :
    singularResolvent r A P *ᵥ b =
      (1 - r)⁻¹ • (P *ᵥ b) +
        fundamentalMatrix (r • (A - P)) *ᵥ (b - P *ᵥ b) := by
  simp only [singularResolvent, Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 1
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Identification of the explicit singular resolvent with `discountValue`. -/
theorem discountValue_eq_singularResolvent {A P : Matrix ι ι ℝ} {r : ℝ}
    (b : ι → ℝ) (hA : ‖r • A‖ < 1)
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P)
    (hr1 : r ≠ 1) (hr : ‖r • (A - P)‖ < 1) :
    discountValue r A b = singularResolvent r A P *ᵥ b := by
  unfold discountValue
  exact (eq_fundamentalMatrix_mulVec_of_discountedHarmonic hA
    (singularResolvent_mulVec_discountedHarmonic b hAP hPA hPP hr1 hr)).symm

/-- Scalar discounting remains contracting strictly inside the unit disc when
the undiscounted operator norm is at most one. -/
theorem norm_smul_lt_one_of_abs_lt_one {A : Matrix ι ι ℝ} {r : ℝ}
    (hA : ‖A‖ ≤ 1) (hr : |r| < 1) : ‖r • A‖ < 1 := by
  by_cases hzero : ‖A‖ = 0
  · simp [norm_eq_zero.mp hzero]
  have hpos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hzero)
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |r| * ‖A‖ < 1 * ‖A‖ := mul_lt_mul_of_pos_right hr hpos
    _ = ‖A‖ := one_mul _
    _ ≤ 1 := hA

/-- On the left unit neighbourhood, eventually `0 < r < 1`, hence `|r| < 1`. -/
theorem eventually_abs_lt_one_left : ∀ᶠ r in 𝓝[<] (1 : ℝ), |r| < 1 := by
  have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 1 := continuousAt_const
  have hid : ContinuousAt (fun r : ℝ => r) 1 := continuousAt_id
  have hpos : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r :=
    hzero.eventually_lt hid (by norm_num)
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr0 hr1
  rw [abs_of_nonneg hr0.le]
  exact hr1

/-- Exact pole-plus-regular-remainder decomposition of the discounted value. -/
theorem discountValue_eq_pole_add_transverse {A P : Matrix ι ι ℝ} {r : ℝ}
    (b : ι → ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖A - P‖ < 1)
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P)
    (hrabs : |r| < 1) (hr1 : r < 1) :
    discountValue r A b =
      (1 - r)⁻¹ • (P *ᵥ b) + discountValue r (A - P) (b - P *ᵥ b) := by
  have hnormA : ‖r • A‖ < 1 := norm_smul_lt_one_of_abs_lt_one hA hrabs
  have hnormB : ‖r • (A - P)‖ < 1 :=
    norm_smul_lt_one_of_abs_lt_one hB.le hrabs
  rw [discountValue_eq_singularResolvent b hnormA hAP hPA hPP
    (ne_of_lt hr1) hnormB, singularResolvent_mulVec]
  rfl

/-- The normalized value converges to the harmonic projection.  Thus the pole
has exact order `1 / (1 - r)`, with leading vector `P *ᵥ b`. -/
theorem tendsto_one_sub_smul_discountValue {A P : Matrix ι ι ℝ}
    (b : ι → ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖A - P‖ < 1)
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P) :
    Tendsto (fun r => (1 - r) • discountValue r A b) (𝓝[<] 1)
      (𝓝 (P *ᵥ b)) := by
  have hdisc : Tendsto (fun r => discountValue r (A - P) (b - P *ᵥ b))
      (𝓝[<] 1) (𝓝 (discountValue 1 (A - P) (b - P *ᵥ b))) :=
    (tendsto_discountValue_one hB _).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => 1 - r) 1 := by fun_prop
    have hglobal : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 0) := by
      simpa using h.tendsto
    exact hglobal.mono_left nhdsWithin_le_nhds
  have hrem : Tendsto (fun r => (1 - r) • discountValue r (A - P) (b - P *ᵥ b))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using hs.smul hdisc
  have hlim : Tendsto
      (fun r => P *ᵥ b + (1 - r) • discountValue r (A - P) (b - P *ᵥ b))
      (𝓝[<] 1) (𝓝 (P *ᵥ b)) := by
    simpa using (tendsto_const_nhds.add hrem)
  refine hlim.congr' ?_
  filter_upwards [eventually_abs_lt_one_left, self_mem_nhdsWithin] with r hrabs hr1
  rw [discountValue_eq_pole_add_transverse b hA hB hAP hPA hPP hrabs hr1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  simp [smul_add, smul_smul, hne]

/-- The scalar norm has the same exact first-order singular rate. -/
theorem tendsto_one_sub_mul_norm_discountValue {A P : Matrix ι ι ℝ}
    (b : ι → ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖A - P‖ < 1)
    (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P) :
    Tendsto (fun r => (1 - r) * ‖discountValue r A b‖) (𝓝[<] 1)
      (𝓝 ‖P *ᵥ b‖) := by
  have h := (tendsto_one_sub_smul_discountValue b hA hB hAP hPA hPP).norm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1.le)]

/-- Row sum one says precisely that every constant vector is harmonic at unit
discount. -/
theorem discountedHarmonic_constant_of_row_sum {A : Matrix ι ι ℝ}
    (hrow : ∀ i, (∑ j, A i j) = 1) (c : ℝ) :
    DiscountedHarmonic A 0 (constantVec (ι := ι) c) := by
  rw [discountedHarmonic_iff_eq_add]
  have hconst : A *ᵥ constantVec (ι := ι) c = constantVec c := by
    funext i
    simp [constantVec, Matrix.mulVec_apply_eq_sum, ← Finset.sum_mul, hrow i]
  rw [hconst]
  simp

/-- Stationary-row specialization: the leading vector is the constant
stationary average `π ⬝ᵥ b`. -/
theorem tendsto_one_sub_smul_discountValue_stationary {A : Matrix ι ι ℝ}
    {π : ι → ℝ} (b : ι → ℝ) (hA : ‖A‖ ≤ 1)
    (hrow : ∀ i, (∑ j, A i j) = 1) (hstat : π ᵥ* A = π)
    (hsum : (∑ i, π i) = 1) (hB : ‖transverse A π‖ < 1) :
    Tendsto (fun r => (1 - r) • discountValue r A b) (𝓝[<] 1)
      (𝓝 (constantVec (π ⬝ᵥ b))) := by
  let P := stationaryProjection π
  have hAP : A * P = P := mul_stationaryProjection_of_row_sum hrow
  have hPA : P * A = P := stationaryProjection_mul_of_vecMul hstat
  have hPP : P * P = P := stationaryProjection_mul_self hsum
  have hB' : ‖A - P‖ < 1 := by simpa [P, transverse] using hB
  have h := tendsto_one_sub_smul_discountValue b hA hB' hAP hPA hPP
  simpa [P, stationaryProjection_mulVec] using h

/-! ### An aperiodic two-room example with a strict transverse contraction -/

/-- A row-stochastic two-room chain with stationary vector `(2/3, 1/3)`. -/
def aperiodicA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2; 1, 0]

/-- The stationary left vector of `aperiodicA`. -/
def aperiodicPi : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- A nonconstant source for the aperiodic example. -/
def aperiodicSource : Fin 2 → ℝ := ![1, 3]

/-- The closed-form discounted value, away from its pole at `r = 1`. -/
def aperiodicValue (r : ℝ) : Fin 2 → ℝ :=
  ![(2 + 3 * r) / (2 - r - r ^ 2), (6 - r) / (2 - r - r ^ 2)]

/-- The stationary average of the source. -/
def aperiodicAverage : ℝ := aperiodicPi ⬝ᵥ aperiodicSource

theorem norm_aperiodicA_le_one : ‖aperiodicA‖ ≤ 1 := by
  apply norm_le_of_row_abs_sum_le zero_le_one
  intro i
  fin_cases i <;> norm_num [aperiodicA, Fin.sum_univ_two]

theorem aperiodicA_row_sum (i : Fin 2) : (∑ j, aperiodicA i j) = 1 := by
  fin_cases i <;> norm_num [aperiodicA, Fin.sum_univ_two]

theorem aperiodicPi_vecMul_aperiodicA : aperiodicPi ᵥ* aperiodicA = aperiodicPi := by
  funext j
  fin_cases j <;>
    norm_num [aperiodicPi, aperiodicA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem sum_aperiodicPi : (∑ i, aperiodicPi i) = 1 := by
  norm_num [aperiodicPi, Fin.sum_univ_two]

theorem norm_transverse_aperiodicA_lt_one :
    ‖transverse aperiodicA aperiodicPi‖ < 1 := by
  have h : ‖transverse aperiodicA aperiodicPi‖ ≤ 2 / 3 := by
    apply norm_le_of_row_abs_sum_le (by norm_num)
    intro i
    fin_cases i <;>
      norm_num [transverse, stationaryProjection, aperiodicA, aperiodicPi,
        Matrix.sub_apply, Fin.sum_univ_two]
  exact h.trans_lt (by norm_num)

theorem aperiodicAverage_eq : aperiodicAverage = 5 / 3 := by
  norm_num [aperiodicAverage, aperiodicPi, aperiodicSource, dotProduct,
    Fin.sum_univ_two]

/-- The constant stationary average is harmonic at unit discount. -/
theorem discountedHarmonic_aperiodicAverage :
    DiscountedHarmonic aperiodicA 0
      (constantVec (ι := Fin 2) aperiodicAverage) :=
  discountedHarmonic_constant_of_row_sum aperiodicA_row_sum _

/-- The general singular theorem gives the exact normalized limit `5/3`. -/
theorem tendsto_one_sub_smul_discountValue_aperiodic :
    Tendsto (fun r => (1 - r) • discountValue r aperiodicA aperiodicSource)
      (𝓝[<] 1) (𝓝 (constantVec (ι := Fin 2) (5 / 3))) := by
  have h := tendsto_one_sub_smul_discountValue_stationary
    (A := aperiodicA) (π := aperiodicPi) aperiodicSource
    norm_aperiodicA_le_one aperiodicA_row_sum aperiodicPi_vecMul_aperiodicA
    sum_aperiodicPi norm_transverse_aperiodicA_lt_one
  rw [show aperiodicPi ⬝ᵥ aperiodicSource = 5 / 3 from aperiodicAverage_eq] at h
  exact h

/-- The rational formula solves the discounted harmonic equation away from
its denominator zero. -/
theorem aperiodicValue_discountedHarmonic {r : ℝ}
    (hr : 2 - r - r ^ 2 ≠ 0) :
    DiscountedHarmonic (r • aperiodicA) aperiodicSource (aperiodicValue r) := by
  rw [discountedHarmonic_iff_eq_add]
  funext i
  fin_cases i <;>
    simp [aperiodicValue, aperiodicSource, aperiodicA, Matrix.smul_mulVec,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] <;>
    field_simp [hr] <;> ring

/-- On the open unit disc the rational formula is exactly `discountValue`. -/
theorem discountValue_aperiodic_eq {r : ℝ} (hr : |r| < 1) :
    discountValue r aperiodicA aperiodicSource = aperiodicValue r := by
  have hr' := abs_lt.mp hr
  have hdenpos : 0 < 2 - r - r ^ 2 := by
    rw [show 2 - r - r ^ 2 = (1 - r) * (r + 2) by ring]
    exact mul_pos (sub_pos.mpr hr'.2) (by linarith [hr'.1])
  have hnorm : ‖r • aperiodicA‖ < 1 :=
    norm_smul_lt_one_of_abs_lt_one norm_aperiodicA_le_one hr
  unfold discountValue
  exact (eq_fundamentalMatrix_mulVec_of_discountedHarmonic hnorm
    (aperiodicValue_discountedHarmonic (ne_of_gt hdenpos))).symm

/-- Numeric resolvent check at `r = 1/2`. -/
theorem discountValue_aperiodic_half :
    discountValue (1 / 2) aperiodicA aperiodicSource = ![14 / 5, 22 / 5] := by
  rw [discountValue_aperiodic_eq (by norm_num)]
  funext i
  fin_cases i <;> norm_num [aperiodicValue]

/-- Numeric normalized-value check at `r = 1/2`. -/
theorem one_sub_smul_discountValue_aperiodic_half :
    (1 - (1 / 2 : ℝ)) • discountValue (1 / 2) aperiodicA aperiodicSource =
      ![7 / 5, 11 / 5] := by
  rw [discountValue_aperiodic_half]
  funext i
  fin_cases i <;> norm_num

/-- The pole and its bounded remainder are visible separately in the closed
form.  The remainder converges to `(-4/9, 8/9)` as `r → 1`. -/
theorem aperiodicValue_eq_pole_add_remainder {r : ℝ}
    (hr1 : r ≠ 1) (hr2 : r ≠ -2) :
    aperiodicValue r = (1 - r)⁻¹ • constantVec (ι := Fin 2) (5 / 3) +
      ![-4 / (3 * (r + 2)), 8 / (3 * (r + 2))] := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have h2 : r + 2 ≠ 0 := by
    intro h
    apply hr2
    linarith
  have hden : 2 - r - r ^ 2 ≠ 0 := by
    rw [show 2 - r - r ^ 2 = (1 - r) * (r + 2) by ring]
    exact mul_ne_zero h1 h2
  funext i
  fin_cases i <;> simp [aperiodicValue, constantVec] <;>
    field_simp [hden, h1, h2] <;> ring

end

end SafeAgents.OpenHier.SingularDiscount.M8

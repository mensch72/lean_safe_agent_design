import Trial.Power.OwnReference.StockOwnExplicitParameterCrossTuple
import Trial.Power.OwnReference.StockOwnIterationRates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit rational own-reference slices with non-unit exponents

The merged explicit-parameter examples use `ζ = η = 1`.  This file supplies
two further rational tuples:

* the **boundary tuple** `(γh, ζ, γr, η) = (1/2, 2, 1, 2)`, where the
  sufficient power bound for uniqueness of the fixed point `1/2` is attained
  with equality;
* the **quadratic-theta tuple** `(1/2, 3, 2, 6)`, where `η / ζ = 2`.

At both tuples all hold/use losses and contraction constants are rational
functions of the strength (with the unavoidable factor `log 2` in the
contraction constant).  Consequently `1/2` is the unique fixed point at every
real strength, the nonnegative-strength extrema are `1/2`, the lower endpoint
orbit is constant, and every orbit in the unit interval converges
geometrically to `1/2`.  At unit strength the rates are bounded explicitly by
`1/8` and `1/2`, giving explicit finite stopping certificates.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterNonUnitTuples

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints
open SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterCrossTuple
open scoped Topology

/-! ## The boundary tuple `(1/2, 2, 1, 2)` -/

/-- The full hold loss at the boundary tuple `(1/2, 2, 1, 2)`. -/
theorem stockHoldLoss_boundary_explicit :
    stockHoldLoss (1 / 2 : ℝ) 2 1 2 = 21 / 10 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_one]

/-- The full use loss at the boundary tuple `(1/2, 2, 1, 2)`. -/
theorem stockUseLoss_boundary_explicit :
    stockUseLoss (1 / 2 : ℝ) 2 1 2 = 14 / 5 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_one]

/-- The contraction constant at the boundary tuple, as a linear function of
strength. -/
theorem stockOwnContractionConstant_boundary_explicit (β : ℝ) :
    stockOwnContractionConstant (1 / 2 : ℝ) 2 1 2 β =
      β / (12 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_boundary_explicit, stockUseLoss_boundary_explicit]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The sufficient power bound is attained with equality at the boundary
tuple. -/
theorem boundary_powerBound_eq :
    (1 + (1 : ℝ)) * ((2 : ℝ) / 2) * (1 / 2 : ℝ) ^ (2 : ℝ) =
      (1 : ℝ) ^ 2 * (2 : ℝ) ^ (-((2 : ℝ) / 2)) := by
  norm_num [Real.rpow_natCast, Real.rpow_neg_one]

/-- At the boundary tuple, `1/2` is the only fixed point at every real
strength. -/
theorem boundary_fixedPoint_iff_half (β x : ℝ) :
    stockOwnFixedPoint (1 / 2 : ℝ) 2 1 2 β x ↔ x = 1 / 2 := by
  exact stockOwnFixedPoint_iff_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num)
    (le_of_eq boundary_powerBound_eq) β x

/-- Both extreme fixed points at the boundary tuple equal `1/2` for
nonnegative strength. -/
theorem boundary_extremes_eq_half {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast (1 / 2 : ℝ) 2 1 2 β = 1 / 2 ∧
      stockOwnGreatest (1 / 2 : ℝ) 2 1 2 β = 1 / 2 := by
  exact stockOwnExtremes_eq_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num)
    (le_of_eq boundary_powerBound_eq) hβ

/-- The lower endpoint orbit at the boundary tuple is exactly constant. -/
theorem stockOwnIterHalf_boundary_explicit (β : ℝ) (n : ℕ) :
    stockOwnIterHalf (1 / 2 : ℝ) 2 1 2 β n = 1 / 2 := by
  exact stockOwnIterHalf_eq_half_of_unique_half boundary_fixedPoint_iff_half β n

/-- Every orbit in the unit interval is geometrically bounded towards `1/2`
at the boundary tuple, with the exact linear contraction constant. -/
theorem dist_stockOwnIterFrom_boundary_le_half {β x₀ : ℝ} (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 2 1 2 β x₀ n) (1 / 2) ≤
      (β / (12 * Real.log 2)) ^ n * (1 / 2) := by
  have hfix : stockOwnFixedPoint (1 / 2 : ℝ) 2 1 2 β (1 / 2) :=
    (boundary_fixedPoint_iff_half β (1 / 2)).2 rfl
  have h := dist_stockOwnIterFrom_fixedPoint_le
    (γh := (1 / 2 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 : ℝ)) (η := (2 : ℝ))
    (β := β) (x₀ := x₀) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hβ hx₀ (by norm_num) hfix n
  rw [stockOwnContractionConstant_boundary_explicit] at h
  have hinit : dist x₀ (1 / 2 : ℝ) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ β / (12 * Real.log 2) :=
    div_nonneg hβ (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n))

/-- Exact strength threshold for strict contraction at the boundary tuple. -/
theorem boundary_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 / 2 : ℝ) 2 1 2 β < 1 ↔
      β < 12 * Real.log 2 := by
  rw [stockOwnContractionConstant_boundary_explicit]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 12 * Real.log 2)]
  simp

/-- The boundary tuple is strictly contracting at unit strength, with rate
below `1/8`. -/
theorem boundary_contraction_unit_lt_eighth :
    stockOwnContractionConstant (1 / 2 : ℝ) 2 1 2 1 < 1 / 8 := by
  rw [stockOwnContractionConstant_boundary_explicit]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 12 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- At unit strength, every unit-interval orbit at the boundary tuple has the
explicit geometric majorant `(1/8)^n / 2`. -/
theorem dist_stockOwnIterFrom_boundary_unit_le {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 2 1 2 1 x₀ n) (1 / 2) ≤
      (1 / 8 : ℝ) ^ n * (1 / 2) := by
  have h := dist_stockOwnIterFrom_boundary_le_half (β := (1 : ℝ)) (by norm_num) hx₀ n
  have hK := boundary_contraction_unit_lt_eighth
  rw [stockOwnContractionConstant_boundary_explicit] at hK
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ (1 : ℝ) / (12 * Real.log 2) := by positivity
  have hpow : ((1 : ℝ) / (12 * Real.log 2)) ^ n ≤ (1 / 8 : ℝ) ^ n :=
    pow_le_pow_left₀ hK0 hK.le n
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))

/-- At unit strength every orbit at the boundary tuple tends to `1/2`. -/
theorem tendsto_stockOwnIterFrom_boundary_unit_half {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => stockOwnIterFrom (1 / 2 : ℝ) 2 1 2 1 x₀ n) atTop
      (𝓝 (1 / 2)) := by
  have hfix : stockOwnFixedPoint (1 / 2 : ℝ) 2 1 2 1 (1 / 2) :=
    (boundary_fixedPoint_iff_half 1 (1 / 2)).2 rfl
  exact tendsto_stockOwnIterFrom_fixedPoint_of_lt_one
    (γh := (1 / 2 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 : ℝ)) (η := (2 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (lt_trans boundary_contraction_unit_lt_eighth (by norm_num)) hx₀
    (by norm_num) hfix

/-- Explicit finite stopping certificate at the boundary tuple: from time `7`
on, every unit-interval orbit is within `10⁻⁶` of `1/2`. -/
theorem dist_stockOwnIterFrom_boundary_unit_lt_millionth_of_seven_le
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : 7 ≤ n) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 2 1 2 1 x₀ n) (1 / 2) < 1 / 1000000 := by
  have h := dist_stockOwnIterFrom_boundary_unit_le hx₀ n
  have hpow : (1 / 8 : ℝ) ^ n ≤ (1 / 8 : ℝ) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hle : (1 / 8 : ℝ) ^ n * (1 / 2) ≤ (1 / 8 : ℝ) ^ 7 * (1 / 2) :=
    mul_le_mul_of_nonneg_right hpow (by norm_num)
  calc
    dist (stockOwnIterFrom (1 / 2 : ℝ) 2 1 2 1 x₀ n) (1 / 2)
        ≤ (1 / 8 : ℝ) ^ n * (1 / 2) := h
    _ ≤ (1 / 8 : ℝ) ^ 7 * (1 / 2) := hle
    _ = 1 / 4194304 := by norm_num
    _ < 1 / 1000000 := by norm_num

/-! ## The quadratic-theta tuple `(1/2, 3, 2, 6)` -/

/-- The full hold loss at the quadratic-theta tuple `(1/2, 3, 2, 6)`. -/
theorem stockHoldLoss_thetaTwo_explicit :
    stockHoldLoss (1 / 2 : ℝ) 3 2 6 = 91 / 27 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The full use loss at the quadratic-theta tuple `(1/2, 3, 2, 6)`. -/
theorem stockUseLoss_thetaTwo_explicit :
    stockUseLoss (1 / 2 : ℝ) 3 2 6 = 550 / 81 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The contraction constant at the quadratic-theta tuple, as a linear
function of strength. -/
theorem stockOwnContractionConstant_thetaTwo_explicit (β : ℝ) :
    stockOwnContractionConstant (1 / 2 : ℝ) 3 2 6 β =
      277 * β / (1092 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_thetaTwo_explicit, stockUseLoss_thetaTwo_explicit]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The power bound is strict at the quadratic-theta tuple. -/
theorem thetaTwo_powerBound :
    (1 + (2 : ℝ)) * ((6 : ℝ) / 3) * (1 / 2 : ℝ) ^ (3 : ℝ) <
      (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-((6 : ℝ) / 3)) := by
  norm_num [Real.rpow_natCast, Real.rpow_neg_natCast]

/-- At the quadratic-theta tuple, `1/2` is the only fixed point at every real
strength. -/
theorem thetaTwo_fixedPoint_iff_half (β x : ℝ) :
    stockOwnFixedPoint (1 / 2 : ℝ) 3 2 6 β x ↔ x = 1 / 2 := by
  exact stockOwnFixedPoint_iff_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num)
    thetaTwo_powerBound.le β x

/-- Both extreme fixed points at the quadratic-theta tuple equal `1/2` for
nonnegative strength. -/
theorem thetaTwo_extremes_eq_half {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast (1 / 2 : ℝ) 3 2 6 β = 1 / 2 ∧
      stockOwnGreatest (1 / 2 : ℝ) 3 2 6 β = 1 / 2 := by
  exact stockOwnExtremes_eq_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num)
    thetaTwo_powerBound.le hβ

/-- The lower endpoint orbit at the quadratic-theta tuple is exactly
constant. -/
theorem stockOwnIterHalf_thetaTwo_explicit (β : ℝ) (n : ℕ) :
    stockOwnIterHalf (1 / 2 : ℝ) 3 2 6 β n = 1 / 2 := by
  exact stockOwnIterHalf_eq_half_of_unique_half thetaTwo_fixedPoint_iff_half β n

/-- Every orbit in the unit interval is geometrically bounded towards `1/2`
at the quadratic-theta tuple, with the exact linear contraction constant. -/
theorem dist_stockOwnIterFrom_thetaTwo_le_half {β x₀ : ℝ} (hβ : 0 ≤ β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 3 2 6 β x₀ n) (1 / 2) ≤
      (277 * β / (1092 * Real.log 2)) ^ n * (1 / 2) := by
  have hfix : stockOwnFixedPoint (1 / 2 : ℝ) 3 2 6 β (1 / 2) :=
    (thetaTwo_fixedPoint_iff_half β (1 / 2)).2 rfl
  have h := dist_stockOwnIterFrom_fixedPoint_le
    (γh := (1 / 2 : ℝ)) (ζ := (3 : ℝ)) (γr := (2 : ℝ)) (η := (6 : ℝ))
    (β := β) (x₀ := x₀) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hβ hx₀ (by norm_num) hfix n
  rw [stockOwnContractionConstant_thetaTwo_explicit] at h
  have hinit : dist x₀ (1 / 2 : ℝ) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ 277 * β / (1092 * Real.log 2) :=
    div_nonneg (mul_nonneg (by norm_num) hβ) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg hK0 n))

/-- Exact linear strength threshold for strict contraction at the
quadratic-theta tuple. -/
theorem thetaTwo_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 / 2 : ℝ) 3 2 6 β < 1 ↔
      277 * β < 1092 * Real.log 2 := by
  rw [stockOwnContractionConstant_thetaTwo_explicit]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 1092 * Real.log 2)]
  simp

/-- The quadratic-theta tuple is strictly contracting at unit strength, with
rate below `1/2`. -/
theorem thetaTwo_contraction_unit_lt_half :
    stockOwnContractionConstant (1 / 2 : ℝ) 3 2 6 1 < 1 / 2 := by
  rw [stockOwnContractionConstant_thetaTwo_explicit]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity : 0 < 1092 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- At unit strength, every unit-interval orbit at the quadratic-theta tuple
has the explicit geometric majorant `(1/2)^n / 2`. -/
theorem dist_stockOwnIterFrom_thetaTwo_unit_le {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 3 2 6 1 x₀ n) (1 / 2) ≤
      (1 / 2 : ℝ) ^ n * (1 / 2) := by
  have h := dist_stockOwnIterFrom_thetaTwo_le_half (β := (1 : ℝ)) (by norm_num) hx₀ n
  have hK := thetaTwo_contraction_unit_lt_half
  rw [stockOwnContractionConstant_thetaTwo_explicit] at hK
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ (277 * (1 : ℝ)) / (1092 * Real.log 2) := by positivity
  have hpow : ((277 * (1 : ℝ)) / (1092 * Real.log 2)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ hK0 hK.le n
  exact h.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))

/-- At unit strength every orbit at the quadratic-theta tuple tends to
`1/2`. -/
theorem tendsto_stockOwnIterFrom_thetaTwo_unit_half {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => stockOwnIterFrom (1 / 2 : ℝ) 3 2 6 1 x₀ n) atTop
      (𝓝 (1 / 2)) := by
  have hfix : stockOwnFixedPoint (1 / 2 : ℝ) 3 2 6 1 (1 / 2) :=
    (thetaTwo_fixedPoint_iff_half 1 (1 / 2)).2 rfl
  exact tendsto_stockOwnIterFrom_fixedPoint_of_lt_one
    (γh := (1 / 2 : ℝ)) (ζ := (3 : ℝ)) (γr := (2 : ℝ)) (η := (6 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (lt_trans thetaTwo_contraction_unit_lt_half (by norm_num)) hx₀
    (by norm_num) hfix

/-- Explicit finite stopping certificate at the quadratic-theta tuple: from
time `20` on, every unit-interval orbit is within `10⁻⁶` of `1/2`. -/
theorem dist_stockOwnIterFrom_thetaTwo_unit_lt_millionth_of_twenty_le
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : 20 ≤ n) :
    dist (stockOwnIterFrom (1 / 2 : ℝ) 3 2 6 1 x₀ n) (1 / 2) < 1 / 1000000 := by
  have h := dist_stockOwnIterFrom_thetaTwo_unit_le hx₀ n
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hle : (1 / 2 : ℝ) ^ n * (1 / 2) ≤ (1 / 2 : ℝ) ^ 20 * (1 / 2) :=
    mul_le_mul_of_nonneg_right hpow (by norm_num)
  calc
    dist (stockOwnIterFrom (1 / 2 : ℝ) 3 2 6 1 x₀ n) (1 / 2)
        ≤ (1 / 2 : ℝ) ^ n * (1 / 2) := h
    _ ≤ (1 / 2 : ℝ) ^ 20 * (1 / 2) := hle
    _ = 1 / 2097152 := by norm_num
    _ < 1 / 1000000 := by norm_num

end SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterNonUnitTuples

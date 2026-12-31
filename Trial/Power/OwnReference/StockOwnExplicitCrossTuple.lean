import Trial.Power.OwnReference.StockOwnCrossTupleContraction
import Trial.Power.OwnReference.StockOwnBetaStatics

/-!
# An explicit zero-gap cross-tuple orbit comparison

At `γh = ζ = η = 1`, `γr = 2`, the unit-strength map has the unique fixed
point `1/2` and explicit contraction constant `3 / (14 * log 2)`.  We compare
its arbitrary physical orbits with the zero-strength map.  The limiting
cross-tuple fixed-point gap is zero, so the general cross-tuple envelope
estimate becomes a geometric synchronization bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitCrossTuple

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.SwitchOwnDynamics
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GlobalDynamics
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleEnvelopeIntervals
open SafeAgents.StockChain.OwnFixedPoint.CrossTupleContraction
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison
open scoped Topology

/-- The hold loss at the explicit unit-parameter, `γr = 2` slice. -/
theorem stockHoldLoss_two_numeric :
    stockHoldLoss 1 1 2 1 = 7 / 2 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The use loss at the explicit unit-parameter, `γr = 2` slice. -/
theorem stockUseLoss_two_numeric :
    stockUseLoss 1 1 2 1 = 13 / 2 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The explicit contraction constant at `γh = ζ = η = β = 1`, `γr = 2`. -/
theorem stockOwnContractionConstant_two_numeric :
    stockOwnContractionConstant 1 1 2 1 1 = 3 / (14 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_two_numeric, stockUseLoss_two_numeric]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The explicit unit-strength map at `γr = 2` is strictly contracting. -/
theorem stockOwnContractionConstant_two_numeric_lt_one :
    stockOwnContractionConstant 1 1 2 1 1 < 1 := by
  rw [stockOwnContractionConstant_two_numeric]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_one (by positivity : 0 < 14 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- Both extreme fixed points of the explicit unit-strength map are `1/2`. -/
theorem stockOwnExtremes_two_numeric :
    stockOwnLeast 1 1 2 1 1 = 1 / 2 ∧
      stockOwnGreatest 1 1 2 1 1 = 1 / 2 := by
  have hunique := (explicit_unique_half_example).2
  exact ⟨hunique _ (stockOwnLeast_fixedPoint (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)),
    hunique _ (stockOwnGreatest_fixedPoint (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))⟩

/-- The zero-strength map is pointwise below the unit-strength map. -/
theorem stockOwnNext_zero_le_one_two_numeric (x : ℝ) :
    stockOwnNext 1 1 2 1 0 x ≤ stockOwnNext 1 1 2 1 1 x := by
  exact stockOwnNext_monotone_beta_stock (by norm_num) (by norm_num)
    (by norm_num) x (by norm_num)

/-- The lower endpoint orbit at zero strength is exactly constant. -/
theorem stockOwnIterHalf_zero_two_numeric (n : ℕ) :
    stockOwnIterHalf 1 1 2 1 0 n = 1 / 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stockOwnIterHalf_succ, ih, stockOwnNext_zero_beta]

/-- After one step, every zero-strength orbit is exactly `1/2`, even from an
arbitrary real initial point. -/
theorem stockOwnIterFrom_zero_two_numeric_succ (x₀ : ℝ) (n : ℕ) :
    stockOwnIterFrom 1 1 2 1 0 x₀ (n + 1) = 1 / 2 := by
  rw [stockOwnIterFrom_succ, stockOwnNext_zero_beta]

/-- Both arbitrary physical orbits lie in the explicit common envelope whose
lower endpoint is `1/2` and whose upper endpoint is the unit-strength orbit
from `1`. -/
theorem stockOwnIterFrom_mem_explicit_crossEnvelope
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom 1 1 2 1 0 x₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 1 n) ∧
      stockOwnIterFrom 1 1 2 1 1 y₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 1 n) := by
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_across
    (γh₁ := (1 : ℝ)) (γh₂ := (1 : ℝ)) (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ))
    (γr₁ := (2 : ℝ)) (γr₂ := (2 : ℝ)) (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ))
    (β₁ := (0 : ℝ)) (β₂ := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun y _ => stockOwnNext_zero_le_one_two_numeric y) hx₀ hy₀ n
  rwa [stockOwnIterHalf_zero_two_numeric] at h

/-- After any positive number of steps, the cross-tuple distance has the
explicit geometric bound with zero limiting gap. -/
theorem dist_explicit_crossTuple_succ_le
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom 1 1 2 1 0 x₀ (n + 1))
        (stockOwnIterFrom 1 1 2 1 1 y₀ (n + 1)) ≤
      (3 / (14 * Real.log 2)) ^ (n + 1) * (1 / 2) := by
  have h := dist_stockOwnIterFrom_le_gap_add_geometric_across
    (γh₁ := (1 : ℝ)) (γh₂ := (1 : ℝ)) (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ))
    (γr₁ := (2 : ℝ)) (γr₂ := (2 : ℝ)) (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ))
    (β₁ := (0 : ℝ)) (β₂ := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun y _ => stockOwnNext_zero_le_one_two_numeric y) hx₀ hy₀ (n + 1)
  have hleast : stockOwnLeast 1 1 2 1 0 = 1 / 2 :=
    stockOwnLeast_zero (by norm_num) (by norm_num) (by norm_num)
  have hgreatest : stockOwnGreatest 1 1 2 1 1 = 1 / 2 :=
    stockOwnExtremes_two_numeric.2
  have hzero : stockOwnContractionConstant 1 1 2 1 0 = 0 := by
    simp [stockOwnContractionConstant]
  simpa [hleast, hgreatest, hzero, stockOwnContractionConstant_two_numeric] using h

/-- The same geometric bound also holds at time zero, hence at every finite
time. -/
theorem dist_explicit_crossTuple_le
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom 1 1 2 1 0 x₀ n)
        (stockOwnIterFrom 1 1 2 1 1 y₀ n) ≤
      (3 / (14 * Real.log 2)) ^ n * (1 / 2) := by
  cases n with
  | zero =>
      simp only [stockOwnIterFrom_zero, pow_zero, one_mul]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx₀.1, hx₀.2, hy₀.1, hy₀.2]
  | succ n =>
      simpa [Nat.succ_eq_add_one] using
        dist_explicit_crossTuple_succ_le hx₀ hy₀ n

/-- In particular, every physical unit-strength orbit approaches `1/2` with
the explicit geometric error bound. -/
theorem dist_explicit_unit_orbit_le_half
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom 1 1 2 1 1 y₀ n) (1 / 2 : ℝ) ≤
      (3 / (14 * Real.log 2)) ^ n * (1 / 2) := by
  have h := dist_explicit_crossTuple_le
    (x₀ := (1 / 2 : ℝ)) (y₀ := y₀) (by constructor <;> norm_num) hy₀ n
  have hlower : stockOwnIterFrom 1 1 2 1 0 (1 / 2 : ℝ) n = 1 / 2 := by
    rw [stockOwnIterFrom_half_eq]
    exact stockOwnIterHalf_zero_two_numeric n
  rw [hlower, dist_comm] at h
  exact h

/-- The two explicit cross-tuple orbits synchronize: their distance tends to
zero, with the geometric majorant proved above. -/
theorem tendsto_dist_explicit_crossTuple_zero
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun n => dist (stockOwnIterFrom 1 1 2 1 0 x₀ n)
      (stockOwnIterFrom 1 1 2 1 1 y₀ n)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ 3 / (14 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hK1 : 3 / (14 * Real.log 2) < 1 := by
    simpa only [stockOwnContractionConstant_two_numeric] using
      stockOwnContractionConstant_two_numeric_lt_one
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_explicit_crossTuple_le hx₀ hy₀ n) ?_
  simpa using hpow.mul_const (2⁻¹ : ℝ)

end SafeAgents.StockChain.OwnFixedPoint.ExplicitCrossTuple

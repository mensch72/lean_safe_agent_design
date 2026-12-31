import Trial.Power.OwnReference.StockOwnExplicitCrossTuple
import Trial.Power.OwnReference.StockOwnSmallBetaNotNecessary
import Trial.Power.OwnReference.CrossTupleFixedPointEnvelopeInter

/-!
# Positive-strength cross-tuple dynamics in the unique-half slice

At `γh = ζ = η = 1` and `γr = 2`, every nonnegative strength has the unique
fixed point `1/2`.  The lower endpoint orbit is therefore constant, not merely
geometrically convergent.  For ordered strengths `a ≤ b`, this gives the common
envelope `[1/2, stockOwnIterOne … b n]` and a cross-tuple orbit bound governed
only by the upper strength's contraction constant.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.PositiveStrengthCrossTuple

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
open SafeAgents.StockChain.OwnFixedPoint.SmallBetaNotNecessary
open SafeAgents.StockChain.OwnFixedPoint.ExplicitCrossTuple
open scoped Topology

/-- Both extreme fixed points are `1/2` at every nonnegative strength in the
unique-half slice. -/
theorem stockOwnExtremes_eq_half_unique_half_slice {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast 1 1 2 1 β = 1 / 2 ∧
      stockOwnGreatest 1 1 2 1 β = 1 / 2 := by
  have hunique := (stockOwnFixedPoint_half_unique_unique_half_slice hβ).2
  exact ⟨hunique _ (stockOwnLeast_fixedPoint (by norm_num) (by norm_num)
      (by norm_num) hβ),
    hunique _ (stockOwnGreatest_fixedPoint (by norm_num) (by norm_num)
      (by norm_num) hβ)⟩

/-- The lower endpoint orbit is exactly constant at every nonnegative strength
in the unique-half slice. -/
theorem stockOwnIterHalf_eq_half_unique_half_slice {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    stockOwnIterHalf 1 1 2 1 β n = 1 / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterHalf_succ, ih]
      exact (stockOwnFixedPoint_half_unique_unique_half_slice hβ).1.symm

/-- The contraction constant at strength `2` in the unique-half slice. -/
theorem stockOwnContractionConstant_strength_two_unique_half_slice :
    stockOwnContractionConstant 1 1 2 1 2 = 3 / (7 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_two_numeric, stockUseLoss_two_numeric]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Strength `2` is still strictly contracting in the unique-half slice. -/
theorem stockOwnContractionConstant_strength_two_unique_half_slice_lt_one :
    stockOwnContractionConstant 1 1 2 1 2 < 1 := by
  rw [stockOwnContractionConstant_strength_two_unique_half_slice]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_one (by positivity : 0 < 7 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- For ordered strengths in the unique-half slice, both arbitrary physical
orbits lie in the explicit common envelope whose lower endpoint is exactly
`1/2` and whose upper endpoint is the upper-strength orbit from `1`. -/
theorem stockOwnIterFrom_mem_unique_half_crossEnvelope
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom 1 1 2 1 a x₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 b n) ∧
      stockOwnIterFrom 1 1 2 1 b y₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 b n) := by
  have hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext 1 1 2 1 a y ≤ stockOwnNext 1 1 2 1 b y := by
    intro y _
    exact stockOwnNext_monotone_beta_stock (by norm_num) (by norm_num)
      (by norm_num) y hab
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_across
    (γh₁ := (1 : ℝ)) (γh₂ := (1 : ℝ)) (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ))
    (γr₁ := (2 : ℝ)) (γr₂ := (2 : ℝ)) (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ))
    (β₁ := a) (β₂ := b)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha hb hnext hx₀ hy₀ n
  rwa [stockOwnIterHalf_eq_half_unique_half_slice ha] at h

/-- Every pair of physical orbits enters the explicit common envelope at time
`n` and remains in that fixed interval at every later time. -/
theorem stockOwnIterFrom_mem_unique_half_crossEnvelope_of_le
    {a b x₀ y₀ : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hnm : n ≤ m) :
    stockOwnIterFrom 1 1 2 1 a x₀ m ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 b n) ∧
      stockOwnIterFrom 1 1 2 1 b y₀ m ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne 1 1 2 1 b n) := by
  have hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext 1 1 2 1 a y ≤ stockOwnNext 1 1 2 1 b y := by
    intro y _
    exact stockOwnNext_monotone_beta_stock (by norm_num) (by norm_num)
      (by norm_num) y hab
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_of_le_across
    (γh₁ := (1 : ℝ)) (γh₂ := (1 : ℝ)) (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ))
    (γr₁ := (2 : ℝ)) (γr₂ := (2 : ℝ)) (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ))
    (β₁ := a) (β₂ := b)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha hb hnext hx₀ hy₀ hnm
  rwa [stockOwnIterHalf_eq_half_unique_half_slice ha] at h

/-- The cross-tuple distance is bounded by the upper strength's geometric rate
alone.  No contraction hypothesis on the lower strength is needed. -/
theorem dist_stockOwnIterFrom_unique_half_cross_le
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom 1 1 2 1 a x₀ n)
        (stockOwnIterFrom 1 1 2 1 b y₀ n) ≤
      stockOwnContractionConstant 1 1 2 1 b ^ n * (1 / 2) := by
  have hmem := stockOwnIterFrom_mem_unique_half_crossEnvelope ha hb hab hx₀ hy₀ n
  have hone := dist_stockOwnIterOne_le_half_mul_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (2 : ℝ)) (η := (1 : ℝ))
    (β := b) (by norm_num) (by norm_num) (by norm_num) hb n
  rw [(stockOwnExtremes_eq_half_unique_half_slice hb).2] at hone
  have hmone : (1 / 2 : ℝ) ≤ stockOwnIterOne 1 1 2 1 b n :=
    (stockOwnIterOne_mem (by norm_num) (by norm_num) (by norm_num) hb n).1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmone)] at hone
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2, hone]

/-- If the upper strength is strictly contracting, every pair of physical
orbits at ordered strengths in the unique-half slice synchronises. -/
theorem tendsto_dist_stockOwnIterFrom_unique_half_cross_zero
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hKb : stockOwnContractionConstant 1 1 2 1 b < 1) :
    Tendsto (fun n => dist (stockOwnIterFrom 1 1 2 1 a x₀ n)
      (stockOwnIterFrom 1 1 2 1 b y₀ n)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ stockOwnContractionConstant 1 1 2 1 b :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num)
      (by norm_num) hb
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hKb
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_stockOwnIterFrom_unique_half_cross_le ha hb hab hx₀ hy₀ n) ?_
  simpa using hpow.mul_const (2⁻¹ : ℝ)

/-- The explicit positive-strength comparison `a = 1`, `b = 2` has rate
`3 / (7 * log 2)`, independently of the two initial points. -/
theorem dist_explicit_positive_strength_crossTuple_le
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom 1 1 2 1 1 x₀ n)
        (stockOwnIterFrom 1 1 2 1 2 y₀ n) ≤
      (3 / (7 * Real.log 2)) ^ n * (1 / 2) := by
  have h := dist_stockOwnIterFrom_unique_half_cross_le
    (a := (1 : ℝ)) (b := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hx₀ hy₀ n
  rwa [stockOwnContractionConstant_strength_two_unique_half_slice] at h

/-- The explicit positive-strength orbits at strengths `1` and `2`
synchronise with the geometric majorant proved above. -/
theorem tendsto_dist_explicit_positive_strength_crossTuple_zero
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun n => dist (stockOwnIterFrom 1 1 2 1 1 x₀ n)
      (stockOwnIterFrom 1 1 2 1 2 y₀ n)) atTop (𝓝 0) := by
  exact tendsto_dist_stockOwnIterFrom_unique_half_cross_zero
    (a := (1 : ℝ)) (b := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hx₀ hy₀ stockOwnContractionConstant_strength_two_unique_half_slice_lt_one

end SafeAgents.StockChain.OwnFixedPoint.PositiveStrengthCrossTuple

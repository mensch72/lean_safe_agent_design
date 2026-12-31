import Trial.Power.OwnReference.StockOwnPositiveStrengthCrossTuple
import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnComparativeStatics

/-!
# Explicit cross-parameter dynamics in two unique-half slices

We compare the own-reference maps at
`A = (γh, ζ, γr, η) = (1/16, 1, 2, 1)` and
`B = (1/8, 1, 1, 1)`.  Both slices have the unique fixed point `1/2` at every
strength, and parameter comparative statics give `A`'s map below `B`'s map.
The lower endpoint orbit at `A` is therefore constant, which yields a common
finite-time envelope and an explicit geometric synchronisation rate.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterCrossTuple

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
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open scoped Topology

/-- The full hold loss at `A = (1/16, 1, 2, 1)`. -/
theorem stockHoldLoss_lower_explicit :
    stockHoldLoss (1 / 16 : ℝ) 1 2 1 = 82 / 17 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The full use loss at `A = (1/16, 1, 2, 1)`. -/
theorem stockUseLoss_lower_explicit :
    stockUseLoss (1 / 16 : ℝ) 1 2 1 = 118 / 17 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The full hold loss at `B = (1/8, 1, 1, 1)`. -/
theorem stockHoldLoss_upper_explicit :
    stockHoldLoss (1 / 8 : ℝ) 1 1 1 = 41 / 18 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The full use loss at `B = (1/8, 1, 1, 1)`. -/
theorem stockUseLoss_upper_explicit :
    stockUseLoss (1 / 8 : ℝ) 1 1 1 = 26 / 9 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The explicit contraction constant at `A`, as a linear function of strength. -/
theorem stockOwnContractionConstant_lower_explicit (β : ℝ) :
    stockOwnContractionConstant (1 / 16 : ℝ) 1 2 1 β =
      9 * β / (82 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_lower_explicit, stockUseLoss_lower_explicit]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The explicit contraction constant at `B`, as a linear function of strength. -/
theorem stockOwnContractionConstant_upper_explicit (β : ℝ) :
    stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 β =
      11 * β / (164 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_upper_explicit, stockUseLoss_upper_explicit]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The power bound certifying the unique-half regime at `A`. -/
theorem lower_powerBound :
    (1 + (2 : ℝ)) * ((1 : ℝ) / 1) * (1 / 16 : ℝ) ^ (1 : ℝ) ≤
      (2 : ℝ) ^ 2 * (2 : ℝ) ^ (-((1 : ℝ) / 1)) := by
  norm_num [Real.rpow_neg_one]

/-- The power bound certifying the unique-half regime at `B`. -/
theorem upper_powerBound :
    (1 + (1 : ℝ)) * ((1 : ℝ) / 1) * (1 / 8 : ℝ) ^ (1 : ℝ) ≤
      (1 : ℝ) ^ 2 * (2 : ℝ) ^ (-((1 : ℝ) / 1)) := by
  norm_num [Real.rpow_neg_one]

/-- At `A`, `1/2` is the only fixed point at every real strength. -/
theorem lower_fixedPoint_iff_half (β x : ℝ) :
    stockOwnFixedPoint (1 / 16 : ℝ) 1 2 1 β x ↔ x = 1 / 2 := by
  exact stockOwnFixedPoint_iff_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num) lower_powerBound β x

/-- At `B`, `1/2` is the only fixed point at every real strength. -/
theorem upper_fixedPoint_iff_half (β x : ℝ) :
    stockOwnFixedPoint (1 / 8 : ℝ) 1 1 1 β x ↔ x = 1 / 2 := by
  exact stockOwnFixedPoint_iff_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num) upper_powerBound β x

/-- Both extreme fixed points at `A` equal `1/2` for nonnegative strength. -/
theorem lower_extremes_eq_half {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast (1 / 16 : ℝ) 1 2 1 β = 1 / 2 ∧
      stockOwnGreatest (1 / 16 : ℝ) 1 2 1 β = 1 / 2 := by
  exact stockOwnExtremes_eq_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num) lower_powerBound hβ

/-- Both extreme fixed points at `B` equal `1/2` for nonnegative strength. -/
theorem upper_extremes_eq_half {β : ℝ} (hβ : 0 ≤ β) :
    stockOwnLeast (1 / 8 : ℝ) 1 1 1 β = 1 / 2 ∧
      stockOwnGreatest (1 / 8 : ℝ) 1 1 1 β = 1 / 2 := by
  exact stockOwnExtremes_eq_half_of_power_bound
    (by norm_num) (by norm_num) (by norm_num) upper_powerBound hβ

/-- If every strength has only the fixed point `1/2`, the iteration from `1/2`
is constant.  No regularity or nonnegativity hypothesis is needed. -/
theorem stockOwnIterHalf_eq_half_of_unique_half
    {γh ζ γr η : ℝ}
    (hunique : ∀ β x : ℝ, stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2)
    (β : ℝ) (n : ℕ) :
    stockOwnIterHalf γh ζ γr η β n = 1 / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [stockOwnIterHalf_succ, ih]
      exact ((hunique β (1 / 2)).2 rfl).symm

/-- The lower endpoint orbit at `A` is exactly constant. -/
theorem stockOwnIterHalf_lower_explicit (β : ℝ) (n : ℕ) :
    stockOwnIterHalf (1 / 16 : ℝ) 1 2 1 β n = 1 / 2 := by
  exact stockOwnIterHalf_eq_half_of_unique_half lower_fixedPoint_iff_half β n

/-- The lower endpoint orbit at `B` is exactly constant. -/
theorem stockOwnIterHalf_upper_explicit (β : ℝ) (n : ℕ) :
    stockOwnIterHalf (1 / 8 : ℝ) 1 1 1 β n = 1 / 2 := by
  exact stockOwnIterHalf_eq_half_of_unique_half upper_fixedPoint_iff_half β n

/-- Parameter comparative statics put the `A` map below the `B` map.  The
intermediate tuple changes only `γh`, then only `γr`. -/
theorem stockOwnNext_lower_le_upper_explicit {β y : ℝ} (hβ : 0 ≤ β)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    stockOwnNext (1 / 16 : ℝ) 1 2 1 β y ≤
      stockOwnNext (1 / 8 : ℝ) 1 1 1 β y := by
  calc
    stockOwnNext (1 / 16 : ℝ) 1 2 1 β y ≤
        stockOwnNext (1 / 8 : ℝ) 1 2 1 β y :=
      stockOwnNext_le_of_gammah_le
        (γh₁ := (1 / 16 : ℝ)) (γh₂ := (1 / 8 : ℝ))
        (ζ := (1 : ℝ)) (γr := (2 : ℝ)) (η := (1 : ℝ)) (β := β) (x := y)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hy
    _ ≤ stockOwnNext (1 / 8 : ℝ) 1 1 1 β y :=
      stockOwnNext_le_of_gammar_le
        (γh := (1 / 8 : ℝ)) (ζ := (1 : ℝ)) (q₁ := (1 : ℝ)) (q₂ := (2 : ℝ))
        (η := (1 : ℝ)) (β := β) (x := y)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hy

/-- The map order persists when the lower strength is at most the upper one. -/
theorem stockOwnNext_lower_le_upper_of_strength_le {a b y : ℝ}
    (hb : 0 ≤ b) (hab : a ≤ b) (hy : y ∈ Icc (0 : ℝ) 1) :
    stockOwnNext (1 / 16 : ℝ) 1 2 1 a y ≤
      stockOwnNext (1 / 8 : ℝ) 1 1 1 b y := by
  calc
    stockOwnNext (1 / 16 : ℝ) 1 2 1 a y ≤
        stockOwnNext (1 / 16 : ℝ) 1 2 1 b y :=
      stockOwnNext_monotone_beta_stock
        (by norm_num) (by norm_num) (by norm_num) y hab
    _ ≤ stockOwnNext (1 / 8 : ℝ) 1 1 1 b y :=
      stockOwnNext_lower_le_upper_explicit hb hy

/-- Both physical orbits lie in the explicit common envelope
`[1/2, stockOwnIterOne B b n]`. -/
theorem stockOwnIterFrom_mem_explicit_parameter_crossEnvelope
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n) ∧
      stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ n ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n) := by
  have hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext (1 / 16 : ℝ) 1 2 1 a y ≤
        stockOwnNext (1 / 8 : ℝ) 1 1 1 b y := by
    intro y hy
    exact stockOwnNext_lower_le_upper_of_strength_le hb hab hy
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_across
    (γh₁ := (1 / 16 : ℝ)) (γh₂ := (1 / 8 : ℝ))
    (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ)) (γr₁ := (2 : ℝ)) (γr₂ := (1 : ℝ))
    (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ)) (β₁ := a) (β₂ := b)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha hb hnext hx₀ hy₀ n
  rwa [stockOwnIterHalf_lower_explicit a n] at h

/-- Every pair of physical orbits enters the explicit envelope at time `n`
and remains in that fixed interval at every later time. -/
theorem stockOwnIterFrom_mem_explicit_parameter_crossEnvelope_of_le
    {a b x₀ y₀ : ℝ} {n m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hnm : n ≤ m) :
    stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ m ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n) ∧
      stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ m ∈
        Icc (1 / 2 : ℝ) (stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n) := by
  have hnext : ∀ y ∈ Icc (0 : ℝ) 1,
      stockOwnNext (1 / 16 : ℝ) 1 2 1 a y ≤
        stockOwnNext (1 / 8 : ℝ) 1 1 1 b y := by
    intro y hy
    exact stockOwnNext_lower_le_upper_of_strength_le hb hab hy
  have h := stockOwnIterFrom_mem_crossEndpointEnvelope_of_le_across
    (γh₁ := (1 / 16 : ℝ)) (γh₂ := (1 / 8 : ℝ))
    (ζ₁ := (1 : ℝ)) (ζ₂ := (1 : ℝ)) (γr₁ := (2 : ℝ)) (γr₂ := (1 : ℝ))
    (η₁ := (1 : ℝ)) (η₂ := (1 : ℝ)) (β₁ := a) (β₂ := b)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha hb hnext hx₀ hy₀ hnm
  rwa [stockOwnIterHalf_lower_explicit a n] at h

/-- The width of the explicit common envelope is controlled by the upper
map's contraction constant alone. -/
theorem stockOwnIterOne_upper_explicit_sub_half_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n - 1 / 2 ≤
      stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b ^ n * (1 / 2) := by
  have hone := dist_stockOwnIterOne_le_half_mul_pow
    (γh := (1 / 8 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 : ℝ)) (η := (1 : ℝ))
    (β := b) (by norm_num) (by norm_num) (by norm_num) hb n
  rw [(upper_extremes_eq_half hb).2] at hone
  have hmone : (1 / 2 : ℝ) ≤ stockOwnIterOne (1 / 8 : ℝ) 1 1 1 b n :=
    (stockOwnIterOne_mem (by norm_num) (by norm_num) (by norm_num) hb n).1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmone)] at hone
  exact hone

/-- Both physical orbits approach the common fixed point `1/2` with the
upper map's geometric majorant. -/
theorem dist_stockOwnIterFrom_explicit_parameter_le_half
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ n) (1 / 2 : ℝ) ≤
        stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b ^ n * (1 / 2) ∧
      dist (stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ n) (1 / 2 : ℝ) ≤
        stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b ^ n * (1 / 2) := by
  have hmem := stockOwnIterFrom_mem_explicit_parameter_crossEnvelope
    ha hb hab hx₀ hy₀ n
  have hwidth := stockOwnIterOne_upper_explicit_sub_half_le hb n
  have hxhalf : (1 / 2 : ℝ) ≤ stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ n :=
    hmem.1.1
  have hyhalf : (1 / 2 : ℝ) ≤ stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ n :=
    hmem.2.1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxhalf),
    Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyhalf)]
  constructor <;> linarith [hmem.1.2, hmem.2.2, hwidth]

/-- The cross-parameter orbit distance has zero limiting gap and is bounded
by the upper map's geometric rate alone. -/
theorem dist_stockOwnIterFrom_explicit_parameter_cross_le
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ n)
        (stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ n) ≤
      stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b ^ n * (1 / 2) := by
  have hmem := stockOwnIterFrom_mem_explicit_parameter_crossEnvelope
    ha hb hab hx₀ hy₀ n
  have hwidth := stockOwnIterOne_upper_explicit_sub_half_le hb n
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2, hwidth]

/-- Ordered-strength cross-parameter orbits synchronise whenever the upper
map is strictly contracting. -/
theorem tendsto_dist_stockOwnIterFrom_explicit_parameter_cross_zero
    {a b x₀ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1) (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hKb : stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b < 1) :
    Tendsto (fun n => dist (stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 a x₀ n)
      (stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 b y₀ n)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 b :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num)
      (by norm_num) hb
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hKb
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_stockOwnIterFrom_explicit_parameter_cross_le
      ha hb hab hx₀ hy₀ n) ?_
  simpa using hpow.mul_const (2⁻¹ : ℝ)

/-- At unit strength the upper map is strictly contracting. -/
theorem stockOwnContractionConstant_upper_unit_lt_one :
    stockOwnContractionConstant (1 / 8 : ℝ) 1 1 1 1 < 1 := by
  rw [stockOwnContractionConstant_upper_explicit]
  norm_num only [mul_one]
  rw [div_lt_one (by positivity : 0 < 164 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- The unit-strength cross-parameter comparison has the fully explicit rate
`11 / (164 * log 2)`, independently of the two initial points. -/
theorem dist_explicit_parameter_crossTuple_le
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 1 x₀ n)
        (stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 1 y₀ n) ≤
      (11 / (164 * Real.log 2)) ^ n * (1 / 2) := by
  have h := dist_stockOwnIterFrom_explicit_parameter_cross_le
    (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hx₀ hy₀ n
  simpa only [stockOwnContractionConstant_upper_explicit, mul_one] using h

/-- The explicit unit-strength cross-parameter orbits synchronise with the
geometric majorant proved above. -/
theorem tendsto_dist_explicit_parameter_crossTuple_zero
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 / 2 : ℝ) 1)
    (hy₀ : y₀ ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun n => dist (stockOwnIterFrom (1 / 16 : ℝ) 1 2 1 1 x₀ n)
      (stockOwnIterFrom (1 / 8 : ℝ) 1 1 1 1 y₀ n)) atTop (𝓝 0) := by
  exact tendsto_dist_stockOwnIterFrom_explicit_parameter_cross_zero
    (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    hx₀ hy₀ stockOwnContractionConstant_upper_unit_lt_one

end SafeAgents.StockChain.OwnFixedPoint.ExplicitParameterCrossTuple

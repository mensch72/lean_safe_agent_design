import Trial.Power.OwnReference.UniformBoxLogTwoQuarterCertificates

/-!
# The log-two quarter uniform boxes as a symbolic strength family

The merged rational certificate fixes the box strength at `B = 1` and the
pointwise strength at `β = log 2`.  Here both strengths vary.  At the quarter
tuple `(γh, ζ, γr, η) = (1/4, 2, 1/32, 2)`, the pointwise constant is
`81β / (135236 log 2)`, while the box with `ρ = 1/32` and `Θ = 1` has factor
`B / (64 log 2)`.  At the simultaneous endpoint `β = B`, their ratio is
therefore the constant `1296 / 33809`.

The uniform factor is below one exactly when `B < 64 log 2`.  At the critical
strength `B = 64 log 2` it equals one, but the endpoint pointwise constant is
still `1296 / 33809 < 1`.  Thus the endpoint has a unique fixed point and an
explicit geometric rate even where the uniform-box contraction certificate
reaches its boundary.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoStrengthFamily

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoQuarterCertificates
open scoped Topology NNReal

/-- The pointwise contraction constant at the log-two quarter tuple, as an
explicit linear function of an arbitrary strength. -/
theorem stockOwnContractionConstant_logTwoQuarterTuple_of_strength (β : ℝ) :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 β =
      81 * β / (135236 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockUseLoss_logTwoQuarterTuple, stockHoldLoss_logTwoQuarterTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The uniform factor for the quarter stock and unit discount box, with
arbitrary strength endpoint `B`. -/
theorem uniformBoxContractionFactor_logTwoQuarterStrengthBox (B : ℝ) :
    uniformBoxContractionFactor B (1 / 32 : ℝ) 1 =
      B / (64 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  rw [Real.rpow_one]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The quarter tuple at the simultaneous strength endpoint `β = B` belongs
to its strength-`B` uniform box whenever `B` is nonnegative. -/
theorem logTwoQuarterStrengthTuple_mem_uniformBox {B : ℝ} (hB : 0 ≤ B) :
    UniformContractionBox B (1 / 32 : ℝ) 1
      (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 B := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hB, le_rfl⟩

/-- At the simultaneous strength endpoint, the pointwise constant is exactly
`1296 / 33809` times the uniform factor; both `B` and `log 2` cancel. -/
theorem stockOwnContractionConstant_logTwoQuarterStrengthTuple_ratio (B : ℝ) :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 B =
      (1296 / 33809) * uniformBoxContractionFactor B (1 / 32 : ℝ) 1 := by
  rw [stockOwnContractionConstant_logTwoQuarterTuple_of_strength,
    uniformBoxContractionFactor_logTwoQuarterStrengthBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The exact gap between the uniform factor and the simultaneous-endpoint
pointwise constant. -/
theorem uniformBoxContractionFactor_sub_logTwoQuarterStrengthTuple (B : ℝ) :
    uniformBoxContractionFactor B (1 / 32 : ℝ) 1 -
      stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 B =
        32513 * B / (2163776 * Real.log 2) := by
  rw [stockOwnContractionConstant_logTwoQuarterTuple_of_strength,
    uniformBoxContractionFactor_logTwoQuarterStrengthBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous endpoint strictly improves on the uniform factor for
every positive box strength. -/
theorem stockOwnContractionConstant_logTwoQuarterStrengthTuple_lt_uniformBox
    {B : ℝ} (hB : 0 < B) :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 B <
      uniformBoxContractionFactor B (1 / 32 : ℝ) 1 := by
  have hgap := uniformBoxContractionFactor_sub_logTwoQuarterStrengthTuple B
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 32513 * B / (2163776 * Real.log 2) := by positivity
  linarith

/-- Strict pointwise contraction at the quarter tuple has the exact strength
threshold `β < 135236 log 2 / 81`. -/
theorem stockOwnContractionConstant_logTwoQuarterStrengthTuple_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2 β < 1 ↔
      β < 135236 * Real.log 2 / 81 := by
  rw [stockOwnContractionConstant_logTwoQuarterTuple_of_strength]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 135236 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 81)]
  constructor <;> intro h <;> nlinarith

/-- The uniform factor on this symbolic strength family is below one exactly
below the critical strength `64 log 2`. -/
theorem uniformBoxContractionFactor_logTwoQuarterStrengthBox_lt_one_iff (B : ℝ) :
    uniformBoxContractionFactor B (1 / 32 : ℝ) 1 < 1 ↔
      B < 64 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [uniformBoxContractionFactor_logTwoQuarterStrengthBox,
    div_lt_one (by positivity : 0 < 64 * Real.log 2)]

/-- Below the exact critical strength, every member of the corresponding
quarter-stock, unit-discount uniform box has a unique own-reference fixed
point. -/
theorem existsUnique_stockOwnFixedPoint_logTwoQuarterStrengthBox
    {B γh ζ γr η β : ℝ} (hB : B < 64 * Real.log 2)
    (hbox : UniformContractionBox B (1 / 32 : ℝ) 1 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x :=
  existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    ((uniformBoxContractionFactor_logTwoQuarterStrengthBox_lt_one_iff B).2 hB)

/-- At the critical box strength, the uniform factor is exactly one. -/
theorem uniformBoxContractionFactor_logTwoQuarterStrengthBox_critical :
    uniformBoxContractionFactor (64 * Real.log 2) (1 / 32 : ℝ) 1 = 1 := by
  rw [uniformBoxContractionFactor_logTwoQuarterStrengthBox]
  exact div_self (by positivity : (64 * Real.log 2) ≠ 0)

/-- At the critical box strength, the simultaneous-endpoint pointwise
constant is nevertheless the small rational number `1296 / 33809`. -/
theorem stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) = 1296 / 33809 := by
  rw [stockOwnContractionConstant_logTwoQuarterStrengthTuple_ratio,
    uniformBoxContractionFactor_logTwoQuarterStrengthBox_critical, mul_one]

/-- The critical endpoint is still a strict pointwise contraction. -/
theorem stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical_lt_one :
    stockOwnContractionConstant (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) < 1 := by
  rw [stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical]
  norm_num

/-- **Critical-strength certificate.**  Even where the uniform factor equals
one, the quarter tuple at strength `64 log 2` has exactly one fixed point. -/
theorem logTwoQuarterStrengthTuple_critical_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact existsUnique_stockOwnFixedPoint_of_contraction_lt_one
    (γh := (1 / 4 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical_lt_one

/-- Every unit-interval orbit at the critical endpoint converges to any fixed
point with the explicit geometric majorant `(1296 / 33809)^n`. -/
theorem dist_stockOwnIterFrom_logTwoQuarterStrengthTuple_critical_le_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) p) (n : ℕ) :
    dist (stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) x₀ n) p ≤ (1296 / 33809 : ℝ) ^ n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le,
      (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 / 4 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (2 : ℝ))
    (β := 64 * Real.log 2) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hx₀ hp hfix n
  rwa [stockOwnContractionConstant_logTwoQuarterStrengthTuple_critical] at hbase

/-- Five iterations suffice for a millionth fixed-point certificate at the
critical non-unit strength, uniformly over unit-interval initial points. -/
theorem dist_stockOwnIterFrom_logTwoQuarterStrengthTuple_critical_lt_millionth_of_five_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) p) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom (1 / 4 : ℝ) 2 (1 / 32 : ℝ) 2
      (64 * Real.log 2) x₀ n) p < 1 / 1000000 := by
  have hbase := dist_stockOwnIterFrom_logTwoQuarterStrengthTuple_critical_le_pow
    hx₀ hfix n
  have hpow : (1296 / 33809 : ℝ) ^ n ≤ (1296 / 33809 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxLogTwoStrengthFamily

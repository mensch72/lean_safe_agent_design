import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# Explicit certificates on a fresh non-unit-strength uniform contraction box

This file works out the box `B = 3/2`, `ρ = 1/48`, `Θ = 2` and its rational
boundary member `(γh, ζ, γr, η, β) = (2/3, 2, 1/48, 4, 3/2)`. All loss
evaluations are rational. The uniform factor is `1 / (32 * log 2)`, while
the simultaneous-endpoint pointwise constant is
`52209 / (6097736 * log 2)`, strictly between `1/100` and `1/80`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsFortyEighthNonUnitCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open scoped Topology NNReal

/-- The common start count at the fresh rational tuple. -/
theorem stockStartCount_twoThirdsFortyEighthNonUnitTuple :
    stockStartCount (2 / 3 : ℝ) 2 = 13 / 9 := by
  norm_num [stockStartCount, Real.rpow_natCast]

/-- The exact hold-tail loss at the fresh rational tuple. -/
theorem stockHoldTailLoss_twoThirdsFortyEighthNonUnitTuple :
    stockHoldTailLoss (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 = 15721 / 32448 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_natCast,
    Real.rpow_neg_natCast]

/-- The exact full hold loss at `(γh, ζ, γr, η) = (2/3, 2, 1/48, 4)`. -/
theorem stockHoldLoss_twoThirdsFortyEighthNonUnitTuple :
    stockHoldLoss (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 = 762217 / 1557504 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact full use loss at `(γh, ζ, γr, η) = (2/3, 2, 1/48, 4)`. -/
theorem stockUseLoss_twoThirdsFortyEighthNonUnitTuple :
    stockUseLoss (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 = 194905 / 389376 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple (β : ℝ) :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 β =
      17403 * β / (3048868 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_twoThirdsFortyEighthNonUnitTuple,
    stockUseLoss_twoThirdsFortyEighthNonUnitTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At the non-unit boundary strength `β = 3/2`, the pointwise constant has
the shorter exact form `52209 / (6097736 * log 2)`. -/
theorem stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_three_halves :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) =
      52209 / (6097736 * Real.log 2) := by
  rw [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The fresh boundary tuple belongs to the box `B = 3/2`, `ρ = 1/48`, `Θ = 2`. -/
theorem twoThirdsFortyEighthNonUnitTuple_mem_uniformBox :
    UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2
      (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (32 * log 2)`. -/
theorem uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 =
      1 / (32 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hnum : (3 / 2 : ℝ) * (1 / 48 : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 1 / 8 := by
    norm_num [Real.rpow_two]
  rw [hnum]
  field_simp [hlog]
  ring

/-- On the whole fresh box the uniform contraction factor is below `1/16`. -/
theorem uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 < 1 / 16 := by
  rw [uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox]
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hden : 0 < 32 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  rw [div_lt_iff₀ hden]
  nlinarith

/-- At the simultaneous endpoints the exact pointwise contraction constant
lies strictly between `1/100` and `1/80`. -/
theorem stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_window :
    1 / 100 < stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) ∧
      stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) < 1 / 80 := by
  rw [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_three_halves]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hden : 0 < 6097736 * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  constructor
  · rw [lt_div_iff₀ hden]
    norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    norm_num
    linarith

/-- Every member of the fresh box has pointwise contraction constant strictly
below `1/16`. -/
theorem twoThirdsFortyEighthNonUnitBox_stockOwnContractionConstant_lt_sixteenth
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 16 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth

/-- **Sharpness witness.** No constant at most `1/100` bounds the pointwise
contraction constant uniformly on this box: the boundary member violates it. -/
theorem not_twoThirdsFortyEighthNonUnitBox_uniform_bound_hundredth :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 100 := by
  intro hbound
  have h := hbound (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2 : ℝ)
    twoThirdsFortyEighthNonUnitTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_window.1]

/-- Strict contraction at the fresh tuple has the exact linear strength
threshold `β < 3048868 * log 2 / 17403`. -/
theorem twoThirdsFortyEighthNonUnitTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 β < 1 ↔
      β < 3048868 * Real.log 2 / 17403 := by
  rw [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 3048868 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 17403)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`208836/762217` times the uniform box factor. -/
theorem stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_ratio :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) =
      (208836 / 762217) *
        uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 := by
  rw [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_three_halves,
    uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The exact gap between the uniform factor and the simultaneous-endpoint
pointwise constant. -/
theorem uniformBoxContractionFactor_sub_twoThirdsFortyEighthNonUnitTuple :
    uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 -
        stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) =
      553381 / (24390944 * Real.log 2) := by
  rw [stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_three_halves,
    uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Even with all three endpoints attained simultaneously, the pointwise
constant is strictly below the uniform factor. -/
theorem stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_lt_uniformBox :
    stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) <
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 := by
  have hgap := uniformBoxContractionFactor_sub_twoThirdsFortyEighthNonUnitTuple
  have hpos : 0 < 553381 / (24390944 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem twoThirdsFortyEighthNonUnitTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    twoThirdsFortyEighthNonUnitTuple_mem_uniformBox
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.trans
      (by norm_num))

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_twoThirdsFortyEighthNonUnitBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x :=
  existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.trans
      (by norm_num))

/-- Five steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial point. -/
theorem dist_stockOwnIterFrom_twoThirdsFortyEighthNonUnitBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- The observable consecutive residual is below one millionth from step five
on, uniformly over the same fresh box. -/
theorem dist_stockOwnIterFrom_succ_twoThirdsFortyEighthNonUnitBox_lt_millionth_of_five_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 5 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le.trans
      (by norm_num))
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step five on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_twoThirdsFortyEighthNonUnitBox_lt_millionth_of_five_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox (3 / 2 : ℝ) (1 / 48 : ℝ) 2 γh ζ γr η β)
    (hn : 5 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ≤ 1 :=
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le.trans
      (by norm_num))
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    (uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.trans
      (by norm_num)) n
  have hpow : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ n ≤
      uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow16 : uniformBoxContractionFactor (3 / 2 : ℝ) (1 / 48 : ℝ) 2 ^ 5 ≤
      (1 / 16 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoThirdsFortyEighthNonUnitBox_lt_sixteenth.le 5
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow16) (by norm_num))

/-- At the fresh boundary tuple itself, every unit-interval orbit has the
explicit pointwise geometric majorant `(1/80)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_twoThirdsFortyEighthNonUnitTuple_le_80th_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) p) (n : ℕ) :
    dist (stockOwnIterFrom (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) x₀ n) p ≤
      (1 / 80 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (2 / 3 : ℝ)) (ζ := (2 : ℝ)) (γr := (1 / 48 : ℝ)) (η := (4 : ℝ))
    (β := (3 / 2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_twoThirdsFortyEighthNonUnitTuple_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step four on. -/
theorem dist_stockOwnIterFrom_twoThirdsFortyEighthNonUnitTuple_lt_millionth_of_four_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) p) (hn : 4 ≤ n) :
    dist (stockOwnIterFrom (2 / 3 : ℝ) 2 (1 / 48 : ℝ) 4 (3 / 2) x₀ n) p <
      1 / 1000000 := by
  have hbase := dist_stockOwnIterFrom_twoThirdsFortyEighthNonUnitTuple_le_80th_pow
    hx₀ hfix n
  have hpow : (1 / 80 : ℝ) ^ n ≤ (1 / 80 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxTwoThirdsFortyEighthNonUnitCertificates

import Trial.Power.OwnReference.UniformBoxOneTwentyEighthQuarticCertificates

/-!
# A quintic-theta uniform box at stock rate one 256th

This file certifies the fresh box `B = 2`, `ρ = 1/256`, `Θ = 5` and its
simultaneous-endpoint member
`(γh, ζ, γr, η, β) = (1, 1, 1/256, 5, 2)`.  No merged certificate reaches the
quintic discount cap `Θ = 5`.

The exact losses are rational.  The uniform box factor is exactly
`1 / (16 * log 2)`, while the endpoint pointwise constant is
`7967 / (131586 * log 2)`.  Both lie in explicit rational windows, giving a
sharpness witness against a uniform bound `87/1000` and a strict uniform bound
`1/11`.  A new algebraic law shows that halving the stock rate while raising
the discount cap by one leaves the uniform box factor unchanged; this relates
the fresh box exactly to the merged quartic box at rate `1/128`.  The usual
contraction, fixed-point and six-step millionth certificates follow.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates
open scoped Topology NNReal

/-- Halving the stock rate while raising the discount cap by one leaves the
uniform box factor unchanged. -/
theorem uniformBoxContractionFactor_halve_rate_succ_theta (B ρ Θ : ℝ) :
    uniformBoxContractionFactor B (ρ / 2) (Θ + 1) =
      uniformBoxContractionFactor B ρ Θ := by
  unfold uniformBoxContractionFactor
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) Θ 1, Real.rpow_one]
  ring

/-- The exact start count at `(γh, ζ) = (1, 1)`. -/
theorem stockStartCount_oneOneTwoFiftySixthQuinticTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold-tail loss at `(γh, ζ, γr, η) = (1, 1, 1/256, 5)`. -/
theorem stockHoldTailLoss_oneOneTwoFiftySixthQuinticTuple :
    stockHoldTailLoss (1 : ℝ) 1 (1 / 256 : ℝ) 5 = 257 / 8192 := by
  norm_num [stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use-tail loss at `γr = 1/256`. -/
theorem stockUseTailLoss_oneOneTwoFiftySixthQuinticTuple :
    stockUseTailLoss (1 / 256 : ℝ) = 257 / 256 := by
  norm_num [stockUseTailLoss]

/-- The exact hold loss at `(γh, ζ, γr, η) = (1, 1, 1/256, 5)`. -/
theorem stockHoldLoss_oneOneTwoFiftySixthQuinticTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 256 : ℝ) 5 = 65793 / 2097152 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use loss at `(γh, ζ, γr, η) = (1, 1, 1/256, 5)`. -/
theorem stockUseLoss_oneOneTwoFiftySixthQuinticTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 256 : ℝ) 5 = 2305 / 65536 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the fresh tuple is linear in
strength. -/
theorem stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 β =
      7967 * β / (263172 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_oneOneTwoFiftySixthQuinticTuple,
    stockUseLoss_oneOneTwoFiftySixthQuinticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- At the boundary strength `β = 2`, the pointwise constant has a short exact
form. -/
theorem stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 =
      7967 / (131586 * Real.log 2) := by
  rw [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The simultaneous-endpoint tuple belongs to the fresh box. -/
theorem oneOneTwoFiftySixthQuinticTuple_mem_uniformBox :
    UniformContractionBox 2 (1 / 256 : ℝ) 5
      (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform factor of the fresh box is exactly `1 / (16 * log 2)`. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Rational bounds for `log 2` used in the windows below. -/
theorem log_two_quintic_window :
    (693147 / 1000000 : ℝ) < Real.log 2 ∧
      Real.log 2 < 693148 / 1000000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- The fresh uniform factor lies strictly between `9/100` and `1/11`. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window :
    (9 / 100 : ℝ) < uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ∧
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 < 1 / 11 := by
  rw [uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox]
  have hlog := log_two_quintic_window
  have hden : 0 < 16 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- The fresh uniform factor is strictly below one. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 < 1 := by
  linarith [uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window.2]

/-- At strength two the pointwise constant lies strictly between `87/1000`
and `1/11`. -/
theorem stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two_window :
    (87 / 1000 : ℝ) <
        stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 < 1 / 11 := by
  rw [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two]
  have hlog := log_two_quintic_window
  have hden : 0 < 131586 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hden]
    norm_num
    linarith [hlog.2]
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hlog.1]

/-- Every member of the fresh box has pointwise contraction constant below
`1/11`. -/
theorem twoTwoFiftySixthQuinticBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window.2

/-- **Sharpness witness.** No constant at most `87/1000` bounds the pointwise
contraction constant uniformly on the fresh box. -/
theorem not_twoTwoFiftySixthQuinticBox_uniform_bound_87_1000 :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 87 / 1000 := by
  intro hbound
  have h := hbound 1 1 (1 / 256 : ℝ) 5 2
    oneOneTwoFiftySixthQuinticTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two_window.1]

/-- Strict contraction at the fresh tuple has an exact linear strength
threshold. -/
theorem oneOneTwoFiftySixthQuinticTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 β < 1 ↔
      β < 263172 * Real.log 2 / 7967 := by
  rw [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 263172 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 7967)]
  constructor <;> intro h <;> nlinarith

/-- At the simultaneous endpoints, the pointwise constant is exactly
`63736/65793` times the uniform box factor. -/
theorem stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_ratio :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 =
      (63736 / 65793) *
        uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 := by
  rw [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two,
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- The exact endpoint ratio lies strictly between `30/31` and `31/32`. -/
theorem oneOneTwoFiftySixthQuinticTuple_ratio_window :
    (30 / 31 : ℝ) < 63736 / 65793 ∧
      (63736 / 65793 : ℝ) < 31 / 32 := by
  norm_num

/-- The exact gap between the uniform factor and the endpoint pointwise
constant. -/
theorem uniformBoxContractionFactor_sub_oneOneTwoFiftySixthQuinticTuple :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 -
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 =
        2057 / (1052688 * Real.log 2) := by
  rw [stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two,
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  norm_num

/-- Even with all three scalar endpoints attained, the pointwise constant is
strictly below the uniform factor. -/
theorem stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 <
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 := by
  have hgap := uniformBoxContractionFactor_sub_oneOneTwoFiftySixthQuinticTuple
  have hpos : 0 < 2057 / (1052688 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  linarith

/-- The fresh factor equals the merged quartic factor at rate `1/128`, by the
halve-rate shift-theta law. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_eq_oneTwentyEighthQuarticBox :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 =
      uniformBoxContractionFactor 2 (1 / 128 : ℝ) 4 := by
  have h := uniformBoxContractionFactor_halve_rate_succ_theta
    (2 : ℝ) (1 / 128 : ℝ) 4
  simpa only [show (1 / 128 : ℝ) / 2 = 1 / 256 by norm_num,
    show (4 : ℝ) + 1 = 5 by norm_num] using h

/-- The fresh factor also equals the merged cubic-theta boundary factor. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_eq_thetaThreeBox :
    uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 =
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 := by
  rw [uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox]
  unfold uniformBoxContractionFactor
  have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h8]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- Doubling the stock rate from the fresh box preserves box membership. -/
theorem twoTwoFiftySixthQuinticBox_subset_rateDoubledBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β) :
    UniformContractionBox 2 (1 / 128 : ℝ) 5 γh ζ γr η β :=
  uniformContractionBox_mono_rate hbox (by norm_num)

/-- Doubling the stock rate doubles the fresh uniform factor. -/
theorem uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_rateDoubled :
    uniformBoxContractionFactor 2 (1 / 128 : ℝ) 5 =
      2 * uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 := by
  have h := uniformBoxContractionFactor_mul_rate 2 2 (1 / 256 : ℝ) 5
  norm_num at h
  exact h

/-- The fresh boundary tuple has exactly one own-reference fixed point. -/
theorem oneOneTwoFiftySixthQuinticTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox
    oneOneTwoFiftySixthQuinticTuple_mem_uniformBox
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one

/-- Every member of the fresh box has exactly one own-reference fixed point. -/
theorem existsUnique_stockOwnFixedPoint_twoTwoFiftySixthQuinticBox
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ γr η β x := by
  exact existsUnique_stockOwnFixedPoint_of_uniformBox hbox
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one

/-- Six steps give a millionth fixed-point error certificate simultaneously
for every parameter tuple in the fresh box and every unit-interval initial
point. -/
theorem dist_stockOwnIterFrom_twoTwoFiftySixthQuinticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ≤ 1 :=
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below one millionth from step six
on, uniformly over the fresh box. -/
theorem dist_stockOwnIterFrom_succ_twoTwoFiftySixthQuinticBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ≤ 1 :=
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one.le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below one millionth from step six on,
uniformly over the fresh box. -/
theorem stockOwnIterOne_sub_half_twoTwoFiftySixthQuinticBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 2 (1 / 256 : ℝ) 5 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hq1 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ≤ 1 :=
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one.le
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox
    uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_lt_one n
  have hpow : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ n ≤
      uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 2 (1 / 256 : ℝ) 5 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0
      uniformBoxContractionFactor_twoTwoFiftySixthQuinticBox_window.2.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- At the fresh boundary tuple, every unit-interval orbit has the explicit
pointwise geometric majorant `(1/11)^n` to any fixed point. -/
theorem dist_stockOwnIterFrom_oneOneTwoFiftySixthQuinticTuple_le_eleventh_pow
    {x₀ p : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 p) (n : ℕ) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 x₀ n) p ≤
      (1 / 11 : ℝ) ^ n := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le, (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 256 : ℝ)) (η := (5 : ℝ))
    (β := (2 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  exact hbase.trans (pow_le_pow_left₀ hK0
    stockOwnContractionConstant_oneOneTwoFiftySixthQuinticTuple_two_window.2.le n)

/-- At the fresh boundary tuple itself, the sharper pointwise rate gives a
millionth fixed-point certificate from step six on. -/
theorem dist_stockOwnIterFrom_oneOneTwoFiftySixthQuinticTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 256 : ℝ) 5 2 x₀ n) p <
      1 / 1000000 := by
  have hbase :=
    dist_stockOwnIterFrom_oneOneTwoFiftySixthQuinticTuple_le_eleventh_pow
      hx₀ hfix n
  have hpow : (1 / 11 : ℝ) ^ n ≤ (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hbase.trans_lt (lt_of_le_of_lt hpow (by norm_num))

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxQuinticThetaCertificates

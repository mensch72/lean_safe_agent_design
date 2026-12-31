import Trial.Power.OwnReference.StockOwnUniformBoxDynamics
import Trial.Power.OwnReference.StockOwnUniformBoxResidual

/-!
# A cubic-theta boundary box and a rational sharpness witness

This file works with the fresh uniform box `B = 1`, `ρ = 1/32`, `Θ = 3`
and the boundary rational member
`(γh, ζ, γr, η, β) = (1, 1, 1/32, 3, 1)`.

The member has exact losses `1057/8192` (hold) and `161/1024` (use), and
pointwise contraction constant `231 β / (4228 log 2)`.  The uniform box
factor is `1 / (16 log 2)`; it lies strictly between `1/12` and `1/11`,
while the unit-strength pointwise constant at the member lies strictly
between `1/13` and `2/25`.  Hence `1/11` is a strict uniform bound on the
whole box, while no constant `≤ 1/13` can bound the pointwise constant
there.  The same box gives a six-step millionth certificate uniformly for
every member and every unit-interval initial point.  Finally, for every
positive-strength, positive-discount parameter tuple, the pointwise
contraction constant is *strictly* below the uniform box factor.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.UniformBoxThetaThreeBoundaryCertificates

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.Contraction
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxDynamics
open SafeAgents.StockChain.OwnFixedPoint.UniformBoxResidual
open scoped Topology NNReal

/-- The common start count at `(γh, ζ) = (1, 1)`. -/
theorem stockStartCount_thetaThreeBoundaryTuple :
    stockStartCount (1 : ℝ) 1 = 2 := by
  norm_num [stockStartCount, Real.rpow_one]

/-- The exact hold loss at `(γh, ζ, γr, η) = (1, 1, 1/32, 3)`. -/
theorem stockHoldLoss_thetaThreeBoundaryTuple :
    stockHoldLoss (1 : ℝ) 1 (1 / 32 : ℝ) 3 = 1057 / 8192 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The exact use loss at `(γh, ζ, γr, η) = (1, 1, 1/32, 3)`. -/
theorem stockUseLoss_thetaThreeBoundaryTuple :
    stockUseLoss (1 : ℝ) 1 (1 / 32 : ℝ) 3 = 161 / 1024 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount,
    Real.rpow_natCast, Real.rpow_neg_natCast]

/-- The pointwise contraction constant at the boundary tuple is an explicit
linear function of strength. -/
theorem stockOwnContractionConstant_thetaThreeBoundaryTuple (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 β =
      231 * β / (4228 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_thetaThreeBoundaryTuple, stockUseLoss_thetaThreeBoundaryTuple]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The boundary tuple belongs to the box `B = 1`, `ρ = 1/32`, `Θ = 3`. -/
theorem thetaThreeBoundaryTuple_mem_uniformBox :
    UniformContractionBox 1 (1 / 32 : ℝ) 3
      (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The uniform box factor for `B = 1`, `ρ = 1/32`, `Θ = 3` is
`1 / (16 log 2)`. -/
theorem uniformBoxContractionFactor_thetaThreeBox :
    uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 =
      1 / (16 * Real.log 2) := by
  unfold uniformBoxContractionFactor
  have h2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  field_simp
  norm_num

/-- The uniform box factor on the cubic-theta box lies strictly between
`1/12` and `1/11`. -/
theorem uniformBoxContractionFactor_thetaThreeBox_window :
    1 / 12 < uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ∧
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 < 1 / 11 := by
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (6932 / 10000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hden : 0 < 16 * Real.log 2 := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [uniformBoxContractionFactor_thetaThreeBox,
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hden]
    norm_num
    linarith [hLhi]
  · rw [uniformBoxContractionFactor_thetaThreeBox,
      div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 11)]
    norm_num
    linarith [hLlo]

/-- At unit strength the pointwise contraction constant at the boundary tuple
lies strictly between `1/13` and `2/25`. -/
theorem stockOwnContractionConstant_thetaThreeBoundaryTuple_unit_window :
    1 / 13 < stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 ∧
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 < 2 / 25 := by
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hLhi : Real.log 2 < (6932 / 10000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hden : 0 < 4228 * Real.log 2 := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  constructor
  · rw [stockOwnContractionConstant_thetaThreeBoundaryTuple,
      lt_div_iff₀ hden]
    norm_num
    linarith [hLhi]
  · rw [stockOwnContractionConstant_thetaThreeBoundaryTuple,
      div_lt_iff₀ hden]
    norm_num
    linarith [hLlo]

/-- Every member of the cubic-theta box has pointwise contraction constant
strictly below `1/11`. -/
theorem thetaThreeBox_stockOwnContractionConstant_lt_eleventh
    {γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 3 γh ζ γr η β) :
    stockOwnContractionConstant γh ζ γr η β < 1 / 11 :=
  (stockOwnContractionConstant_le_uniform_box hbox).trans_lt
    (uniformBoxContractionFactor_thetaThreeBox_window.2)

/-- The same cube box has no uniform contraction constant at most `1/13`:
the boundary member violates such a bound. -/
theorem not_thetaThreeBox_uniform_bound_thirteenth :
    ¬ ∀ γh ζ γr η β : ℝ,
      UniformContractionBox 1 (1 / 32 : ℝ) 3 γh ζ γr η β →
        stockOwnContractionConstant γh ζ γr η β ≤ 1 / 13 := by
  intro hbound
  have h := hbound 1 1 (1 / 32 : ℝ) 3 1 thetaThreeBoundaryTuple_mem_uniformBox
  linarith [stockOwnContractionConstant_thetaThreeBoundaryTuple_unit_window.1]

/-- The boundary tuple's pointwise contraction constant is separated from the
uniform box factor by the rational number `1/12`. -/
theorem stockOwnContractionConstant_thetaThreeBoundaryTuple_lt_uniformBox :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 <
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 := by
  have hpoint := stockOwnContractionConstant_thetaThreeBoundaryTuple_unit_window.2
  have hbox := uniformBoxContractionFactor_thetaThreeBox_window.1
  linarith

/-- Strict contraction at the boundary tuple has the exact linear strength
threshold `β < 4228 log 2 / 231`. -/
theorem thetaThreeBoundaryTuple_contraction_lt_one_iff (β : ℝ) :
    stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 β < 1 ↔
      β < 4228 * Real.log 2 / 231 := by
  rw [stockOwnContractionConstant_thetaThreeBoundaryTuple]
  have hLpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 4228 * Real.log 2 := by positivity
  rw [div_lt_one hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 231)]
  constructor <;> intro h <;> nlinarith

/-- Every member of the cubic-theta box and every unit-interval initial point
is within a millionth of every fixed point after six iterations. -/
theorem dist_stockOwnIterFrom_thetaThreeBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ p : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n) p < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hqlt := uniformBoxContractionFactor_thetaThreeBox_window.2
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ≤ 1 :=
    (hqlt.trans (by norm_num : (1 : ℝ) / 11 < 1)).le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_uniformBox hbox hx₀ hfix n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 hqlt.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The observable consecutive residual is below a millionth from step six on,
uniformly over the cubic-theta box. -/
theorem dist_stockOwnIterFrom_succ_thetaThreeBox_lt_millionth_of_six_le
    {γh ζ γr η β x₀ : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 3 γh ζ γr η β)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom γh ζ γr η β x₀ n)
      (stockOwnIterFrom γh ζ γr η β x₀ (n + 1)) < 1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hqlt := uniformBoxContractionFactor_thetaThreeBox_window.2
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ≤ 1 :=
    (hqlt.trans (by norm_num : (1 : ℝ) / 11 < 1)).le
  have hbase := dist_stockOwnIterFrom_succ_le_uniformBox_pow hbox hx₀ n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hpow11 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 hqlt.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The endpoint-envelope width is below a millionth from step six on,
uniformly over the cubic-theta box. -/
theorem stockOwnIterOne_sub_half_thetaThreeBox_lt_millionth_of_six_le
    {γh ζ γr η β : ℝ} {n : ℕ}
    (hbox : UniformContractionBox 1 (1 / 32 : ℝ) 3 γh ζ γr η β) (hn : 6 ≤ n) :
    stockOwnIterOne γh ζ γr η β n - stockOwnIterHalf γh ζ γr η β n <
      1 / 1000000 := by
  have hq0 : 0 ≤ uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 :=
    uniformBoxContractionFactor_nonneg (by norm_num) (by norm_num)
  have hqlt := uniformBoxContractionFactor_thetaThreeBox_window.2
  have hq1 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 < 1 :=
    hqlt.trans (by norm_num : (1 : ℝ) / 11 < 1)
  have hbase := stockOwnIterOne_sub_half_le_uniformBox hbox hq1 n
  have hpow : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ n ≤
      uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 :=
    pow_le_pow_of_le_one hq0 hq1.le hn
  have hpow11 : uniformBoxContractionFactor 1 (1 / 32 : ℝ) 3 ^ 6 ≤
      (1 / 11 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hq0 hqlt.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow11) (by norm_num))

/-- The boundary tuple has exactly one own-reference fixed point. -/
theorem thetaThreeBoundaryTuple_existsUnique_fixedPoint :
    ∃! x : ℝ, stockOwnFixedPoint (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 x :=
  existsUnique_stockOwnFixedPoint_of_uniformBox
    thetaThreeBoundaryTuple_mem_uniformBox
    ((uniformBoxContractionFactor_thetaThreeBox_window.2).trans
      (by norm_num : (1 : ℝ) / 11 < 1))

/-- At the boundary tuple itself, six iterations give a millionth fixed-point
certificate using the sharper pointwise rate `2/25`. -/
theorem dist_stockOwnIterFrom_thetaThreeBoundaryTuple_lt_millionth_of_six_le
    {x₀ p : ℝ} {n : ℕ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hfix : stockOwnFixedPoint (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 p) (hn : 6 ≤ n) :
    dist (stockOwnIterFrom (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 x₀ n) p <
      1 / 1000000 := by
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(stockOwnFixedPoint_bounds hfix).1.le,
      (stockOwnFixedPoint_bounds hfix).2.le⟩
  have hK0 : 0 ≤ stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 :=
    stockOwnContractionConstant_nonneg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hKlt := stockOwnContractionConstant_thetaThreeBoundaryTuple_unit_window.2
  have hK1 : stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 ≤ 1 :=
    (hKlt.trans (by norm_num : (2 : ℝ) / 25 < 1)).le
  have hbase := dist_stockOwnIterFrom_fixedPoint_le_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 32 : ℝ)) (η := (3 : ℝ))
    (β := (1 : ℝ)) (x₀ := x₀) (p := p)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hp hfix n
  have hpow : stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 ^ n ≤
      stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 ^ 6 :=
    pow_le_pow_of_le_one hK0 hK1 hn
  have hpow25 : stockOwnContractionConstant (1 : ℝ) 1 (1 / 32 : ℝ) 3 1 ^ 6 ≤
      (2 / 25 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hK0 hKlt.le 6
  exact hbase.trans_lt (lt_of_le_of_lt (hpow.trans hpow25) (by norm_num))

/-- **Strict non-attainment of the uniform box bound.**  On any uniform box,
if the strength and robot discount are strictly positive, then the
pointwise contraction constant is strictly below the uniform box factor. -/
theorem stockOwnContractionConstant_lt_uniform_box_of_pos
    {B ρ Θ γh ζ γr η β : ℝ}
    (hbox : UniformContractionBox B ρ Θ γh ζ γr η β)
    (hβ : 0 < β) (hγr : 0 < γr) :
    stockOwnContractionConstant γh ζ γr η β <
      uniformBoxContractionFactor B ρ Θ := by
  set A : ℝ := (stockStartCount γh ζ) ^ (-(η / ζ)) with hA
  set q : ℝ := (2 : ℝ) ^ (-(η / ζ)) with hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ0 : 0 ≤ ρ := hbox.hγr_nonneg.trans hbox.hγr_le
  have hBpos : 0 < B := lt_of_lt_of_le hβ hbox.hβ_le
  have hρpos : 0 < ρ := lt_of_lt_of_le hγr hbox.hγr_le
  have hbase_pos : 0 < stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hbox.hγh_pos.le ζ
    linarith
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hbase_pos _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hbase_ge_one : 1 ≤ stockStartCount γh ζ := by
    unfold stockStartCount
    have := Real.rpow_nonneg hbox.hγh_pos.le ζ
    linarith
  have hbase_le_two : stockStartCount γh ζ ≤ 2 := by
    unfold stockStartCount
    have hpow_le : γh ^ ζ ≤ 1 := by
      have h := Real.rpow_le_rpow hbox.hγh_pos.le hbox.hγh_le_one hbox.hζ_pos.le
      simpa [Real.one_rpow] using h
    linarith
  have hpow_nonpos : -(η / ζ) ≤ 0 := by linarith [hbox.hθ_pos]
  have hA_le_one : A ≤ 1 := by
    rw [hA]
    simpa using Real.rpow_le_one_of_one_le_of_nonpos hbase_ge_one hpow_nonpos
  have hq_le_one : q ≤ 1 := by
    rw [hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hpow_nonpos
  have hA_ge : (2 : ℝ) ^ (-Θ) ≤ A := by
    rw [hA]
    have h1 : (2 : ℝ) ^ (-(η / ζ)) ≤
        (stockStartCount γh ζ) ^ (-(η / ζ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le_two hpow_nonpos
    have h2 : (2 : ℝ) ^ (-Θ) ≤ (2 : ℝ) ^ (-(η / ζ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith [hbox.hθ_le] : -Θ ≤ -(η / ζ))
    exact h2.trans h1
  have hH_eq : stockHoldLoss γh ζ γr η =
      A * (1 + γr) + γr ^ 2 * q := by
    simp only [stockHoldLoss, stockHoldTailLoss, stockStartCount, hA, hq]
    ring
  have hU_sub_H : stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η =
      γr * (1 + γr - A - γr * q) := by
    simp only [stockUseLoss, stockHoldLoss, stockHoldTailLoss, stockUseTailLoss,
      stockStartCount, hA, hq]
    ring
  have hD_nonneg : 0 ≤ 1 + γr - A - γr * q := by
    nlinarith [hA_le_one, hq_le_one, hbox.hγr_nonneg,
      mul_nonneg hbox.hγr_nonneg (sub_nonneg.mpr hq_le_one)]
  have hD_le : 1 + γr - A - γr * q ≤ 1 + γr := by
    nlinarith [hA_pos, hq_pos, hγr, mul_pos hγr hq_pos]
  have hnum_le : γr * (1 + γr - A - γr * q) ≤ ρ * (1 + γr) := by
    calc
      γr * (1 + γr - A - γr * q) ≤ γr * (1 + γr) :=
        mul_le_mul_of_nonneg_left hD_le hbox.hγr_nonneg
      _ ≤ ρ * (1 + γr) :=
        mul_le_mul_of_nonneg_right hbox.hγr_le (by linarith)
  have hH_gt : (2 : ℝ) ^ (-Θ) * (1 + γr) < stockHoldLoss γh ζ γr η := by
    rw [hH_eq]
    have h1 : (2 : ℝ) ^ (-Θ) * (1 + γr) ≤ A * (1 + γr) :=
      mul_le_mul_of_nonneg_right hA_ge (by linarith)
    have h2 : 0 < γr ^ 2 * q := by positivity
    nlinarith
  have hHpos : 0 < stockHoldLoss γh ζ γr η :=
    stockHoldLoss_pos hbox.hγh_pos.le hbox.hγr_nonneg
  have h2Θ_pos : 0 < (2 : ℝ) ^ Θ := Real.rpow_pos_of_pos (by norm_num) Θ
  have h1g : 0 < 1 + γr := by linarith
  have hden_pos : 0 < (2 : ℝ) ^ (-Θ) * (1 + γr) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h1g
  have hratio_lt : (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      stockHoldLoss γh ζ γr η < ρ * (2 : ℝ) ^ Θ := by
    rw [hU_sub_H]
    have hstep1 :
        γr * (1 + γr - A - γr * q) / stockHoldLoss γh ζ γr η ≤
          ρ * (1 + γr) / stockHoldLoss γh ζ γr η :=
      div_le_div_of_nonneg_right hnum_le hHpos.le
    have hstep2 :
        ρ * (1 + γr) / stockHoldLoss γh ζ γr η <
          ρ * (1 + γr) / ((2 : ℝ) ^ (-Θ) * (1 + γr)) := by
      rw [div_lt_div_iff₀ hHpos hden_pos]
      have hρ1 : 0 < ρ * (1 + γr) := mul_pos hρpos h1g
      nlinarith
    have hstep3 :
        ρ * (1 + γr) / ((2 : ℝ) ^ (-Θ) * (1 + γr)) = ρ * (2 : ℝ) ^ Θ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) Θ]
      have h2Θ_ne : (2 : ℝ) ^ Θ ≠ 0 := h2Θ_pos.ne'
      field_simp [h2Θ_ne, h1g.ne']
    exact hstep1.trans_lt (hstep2.trans_eq hstep3)
  have hR_nonneg : 0 ≤ (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      stockHoldLoss γh ζ γr η := by
    have hnum : 0 ≤ stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η := by
      rw [hU_sub_H]
      exact mul_nonneg hbox.hγr_nonneg hD_nonneg
    exact div_nonneg hnum hHpos.le
  have hmul_lt : β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
      stockHoldLoss γh ζ γr η) < B * ρ * (2 : ℝ) ^ Θ := by
    have h1 : β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) ≤
        B * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
          stockHoldLoss γh ζ γr η) :=
      mul_le_mul_of_nonneg_right hbox.hβ_le hR_nonneg
    have h2' : B * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) <
        B * (ρ * (2 : ℝ) ^ Θ) :=
      mul_lt_mul_of_pos_left hratio_lt hBpos
    have h2 : B * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) < B * ρ * (2 : ℝ) ^ Θ := by
      simpa [mul_assoc] using h2'
    exact h1.trans_lt h2
  have hK_eq : stockOwnContractionConstant γh ζ γr η β =
      β * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        stockHoldLoss γh ζ γr η) / (4 * Real.log 2) := by
    unfold stockOwnContractionConstant
    field_simp [hHpos.ne', hlog2.ne']
  rw [hK_eq, uniformBoxContractionFactor]
  exact div_lt_div_of_pos_right hmul_lt (by positivity)

end SafeAgents.StockChain.OwnFixedPoint.UniformBoxThetaThreeBoundaryCertificates
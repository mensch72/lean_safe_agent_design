import Trial.Power.Axioms.TwoRatesStockOwnContinuity

/-!
# An exact saddle-node and a discontinuous least own-reference branch

The parameters below are chosen so that all losses are rational.  At strength
`2 * log 2`, the fixed-point equation in the middle reference regime is a cubic
with a double root at `25 / 34` and another root at `225 / 289`.  For every
larger strength there is no fixed point below `3 / 4`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SaddleNode

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open Filter Set
open scoped Topology

/-- The common exponent used in the exact saddle-node example. -/
noncomputable def saddleTheta : ℝ := -Real.logb 2 (81 / 850)

/-- The human parameter giving `(1 + γh) ^ (-saddleTheta) = 9 / 100`. -/
noncomputable def saddleGammaH : ℝ :=
  (9 / 100 : ℝ) ^ (-1 / saddleTheta) - 1

/-- The critical strength in the exact saddle-node example. -/
noncomputable def saddleBeta : ℝ := 2 * Real.log 2

theorem saddleTheta_pos : 0 < saddleTheta := by
  have h : Real.logb 2 (81 / 850 : ℝ) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  unfold saddleTheta
  linarith

theorem saddle_two_rpow : (2 : ℝ) ^ (-saddleTheta) = 81 / 850 := by
  rw [show -saddleTheta = Real.logb 2 (81 / 850) by simp [saddleTheta]]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem saddleGammaH_pos : 0 < saddleGammaH := by
  have hpow : 1 < (9 / 100 : ℝ) ^ (-1 / saddleTheta) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) saddleTheta_pos)
  unfold saddleGammaH
  linarith

theorem saddle_startCount : stockStartCount saddleGammaH 1 =
    (9 / 100 : ℝ) ^ (-1 / saddleTheta) := by
  simp [stockStartCount, saddleGammaH]

theorem saddle_start_rpow :
    (stockStartCount saddleGammaH 1) ^ (-saddleTheta) = 9 / 100 := by
  rw [saddle_startCount, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9 / 100)]
  have hθ : saddleTheta ≠ 0 := saddleTheta_pos.ne'
  convert Real.rpow_one (9 / 100 : ℝ) using 1
  field_simp

theorem saddle_holdTailLoss :
    stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta = 63 / 250 := by
  simp only [stockHoldTailLoss, div_one]
  rw [saddle_start_rpow, saddle_two_rpow]
  norm_num

theorem saddle_useTailLoss : stockUseTailLoss (17 / 10) = 27 / 10 := by
  norm_num [stockUseTailLoss]

theorem saddle_holdLoss :
    stockHoldLoss saddleGammaH 1 (17 / 10) saddleTheta = 324 / 625 := by
  simp only [stockHoldLoss, div_one]
  rw [saddle_start_rpow, saddle_holdTailLoss]
  norm_num

theorem saddle_useLoss :
    stockUseLoss saddleGammaH 1 (17 / 10) saddleTheta = 117 / 25 := by
  simp only [stockUseLoss, div_one]
  rw [saddle_start_rpow, saddle_useTailLoss]
  norm_num

theorem saddle_ownLoss (x : ℝ) :
    stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x =
      9 * (325 - 289 * x) / 625 := by
  unfold stockOwnLoss
  rw [saddle_holdLoss, saddle_useLoss]
  ring

theorem saddle_beta_pos : 0 < saddleBeta := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold saddleBeta
  linarith

/-- The reference at `1 / 2` is above the use power in the example. -/
theorem saddle_ref_half :
    stockUseAfter (17 / 10) <
      stockOwnRef saddleGammaH 1 (17 / 10) saddleTheta (1 / 2) := by
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta (1 / 2) := by
    rw [saddle_ownLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  unfold stockUseAfter stockOwnRef
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
  rw [saddle_ownLoss, saddle_useTailLoss]
  norm_num

/-- Strict loss inequalities are exactly the middle reference regime. -/
theorem saddle_ref_bounds_of_middle {x : ℝ}
    (hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10)) :
    stockUseAfter (17 / 10) < stockOwnRef saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnRef saddleGammaH 1 (17 / 10) saddleTheta x <
        stockHoldAfter saddleGammaH 1 (17 / 10) saddleTheta := by
  have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
    rw [saddle_holdTailLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
  constructor
  · unfold stockUseAfter stockOwnRef
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hL hU]
    exact hm.2
  · unfold stockOwnRef stockHoldAfter
    rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hH hL]
    exact hm.1

/-- The whole interval from `1 / 2` to `3 / 4` is in the middle regime. -/
theorem saddle_middle_of_mem {x : ℝ} (hx : x ∈ Set.Icc (1 / 2) (3 / 4)) :
    stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10) := by
  rw [saddle_holdTailLoss, saddle_ownLoss, saddle_useTailLoss]
  constructor <;> nlinarith [hx.1, hx.2]

/-- In the middle regime the kink difference is a single logarithm. -/
theorem saddle_delta_eq_logb {x : ℝ}
    (hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10)) :
    stockOwnDelta saddleGammaH 1 (17 / 10) saddleTheta x =
      Real.logb 2 (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
        stockUseTailLoss (17 / 10)) := by
  have hb := saddle_ref_bounds_of_middle hm
  have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
    rw [saddle_holdTailLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
  rw [stockOwnDelta_eq_of_between hb.1.le hb.2.le]
  unfold stockOwnRef stockUseAfter
  rw [Real.logb_div hL.ne' hU.ne']
  ring

theorem saddle_delta_neg {x : ℝ}
    (hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10)) :
    stockOwnDelta saddleGammaH 1 (17 / 10) saddleTheta x < 0 := by
  have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
    rw [saddle_holdTailLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
  rw [saddle_delta_eq_logb hm]
  exact Real.logb_neg (by norm_num) (div_pos hL hU) ((div_lt_one hU).2 hm.2)

/-- At the critical strength, `φ` is the logarithm of a rational function. -/
theorem saddle_phi_eq_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10)) :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x =
      Real.log (x * (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
        stockUseTailLoss (17 / 10)) ^ 2 / (1 - x)) := by
  have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
    rw [saddle_holdTailLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
  have hy : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
      stockUseTailLoss (17 / 10) := div_pos hL hU
  have hlog2 : Real.log 2 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hβlog : saddleBeta * Real.logb 2
      (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x / stockUseTailLoss (17 / 10)) =
      2 * Real.log (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
        stockUseTailLoss (17 / 10)) := by
    unfold saddleBeta Real.logb
    field_simp [hlog2]
  unfold stockOwnPhi
  rw [saddle_delta_eq_logb hm, hβlog]
  rw [Real.log_div (by linarith : (1 - x) ≠ 0) hx0.ne']
  rw [Real.log_div (by positivity : x *
    (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
      stockUseTailLoss (17 / 10)) ^ 2 ≠ 0) (by linarith : (1 - x) ≠ 0)]
  rw [Real.log_mul hx0.ne' (pow_pos hy 2).ne', Real.log_pow]
  norm_num
  ring

/-- The rational cubic whose sign is the sign of the critical `φ`. -/
def saddleCubic (x : ℝ) : ℝ :=
  4 * x * (325 - 289 * x) ^ 2 - 140625 * (1 - x)

theorem saddleCubic_factor (x : ℝ) :
    saddleCubic x = 4 * 289 ^ 2 * (x - 25 / 34) ^ 2 * (x - 225 / 289) := by
  unfold saddleCubic
  ring

theorem saddle_phi_neg_iff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x < stockUseTailLoss (17 / 10)) :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x < 0 ↔
      saddleCubic x < 0 := by
  rw [saddle_phi_eq_log hx0 hx1 hm]
  set R : ℝ := x * (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
    stockUseTailLoss (17 / 10)) ^ 2 / (1 - x) with hRdef
  have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
    rw [saddle_holdTailLoss]
    norm_num
  have hU : 0 < stockUseTailLoss (17 / 10) := by
    rw [saddle_useTailLoss]
    norm_num
  have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
  have hRpos : 0 < R := by
    rw [hRdef]
    positivity
  have hden : 0 < 140625 * (1 - x) := by positivity
  have hratio : R - 1 = saddleCubic x / (140625 * (1 - x)) := by
    rw [hRdef, saddle_ownLoss, saddle_useTailLoss]
    unfold saddleCubic
    field_simp [(sub_pos.mpr hx1).ne'] ; ring
  rw [Real.log_neg_iff hRpos]
  constructor
  · intro h
    have hsub : R - 1 < 0 := by linarith
    rw [hratio] at hsub
    have h' := (div_lt_iff₀ hden).mp hsub
    simpa using h'
  · intro h
    have hdiv : saddleCubic x / (140625 * (1 - x)) < 0 :=
      (div_lt_iff₀ hden).2 (by simpa using h)
    have hsub : R - 1 < 0 := by rwa [hratio]
    linarith

/-- The double root is a fixed point at the critical strength. -/
theorem saddle_fixed_double_root :
    stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (25 / 34) := by
  have hp0 : (0 : ℝ) < 25 / 34 := by norm_num
  have hp1 : (25 / 34 : ℝ) < 1 := by norm_num
  have hm := saddle_middle_of_mem (x := (25 / 34 : ℝ)) (by constructor <;> norm_num)
  apply (stockOwnFixedPoint_iff_phi hp0 hp1).2
  rw [saddle_phi_eq_log hp0 hp1 hm, saddle_ownLoss, saddle_useTailLoss]
  norm_num

/-- The separate high root is also a fixed point at the critical strength. -/
theorem saddle_fixed_high_root :
    stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta (225 / 289) := by
  have hp0 : (0 : ℝ) < 225 / 289 := by norm_num
  have hp1 : (225 / 289 : ℝ) < 1 := by norm_num
  have hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
      stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta (225 / 289) ∧
    stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta (225 / 289) <
      stockUseTailLoss (17 / 10) := by
    rw [saddle_holdTailLoss, saddle_ownLoss, saddle_useTailLoss]
    constructor <;> norm_num
  apply (stockOwnFixedPoint_iff_phi hp0 hp1).2
  rw [saddle_phi_eq_log hp0 hp1 hm, saddle_ownLoss, saddle_useTailLoss]
  norm_num

theorem saddle_fixed_gt_half {β x : ℝ} (hβ : 0 < β)
    (hx : stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta β x) :
    1 / 2 < x := by
  exact stockOwnFixedPoint_gt_half_of_ref_half_gt saddleGammaH_pos
    (by simpa using saddleTheta_pos) (by norm_num) saddle_ref_half hβ hx

theorem saddle_cubic_neg_of_mem_of_ne {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 2) (3 / 4)) (hne : x ≠ 25 / 34) :
    saddleCubic x < 0 := by
  rw [saddleCubic_factor]
  apply mul_neg_of_pos_of_neg
  · exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  · linarith [hx.2]

theorem saddle_phi_critical_neg_of_mem_of_ne {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 2) (3 / 4)) (hne : x ≠ 25 / 34) :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x < 0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := by linarith [hx.2]
  exact (saddle_phi_neg_iff hx0 hx1 (saddle_middle_of_mem hx)).2
    (saddle_cubic_neg_of_mem_of_ne hx hne)

theorem saddle_phi_critical_nonpos {x : ℝ} (hx : x ∈ Set.Icc (1 / 2) (3 / 4)) :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x ≤ 0 := by
  by_cases hne : x = 25 / 34
  · subst x
    have hp0 : (0 : ℝ) < 25 / 34 := by norm_num
    have hp1 : (25 / 34 : ℝ) < 1 := by norm_num
    rw [(stockOwnFixedPoint_iff_phi hp0 hp1).1 saddle_fixed_double_root]
  · exact (saddle_phi_critical_neg_of_mem_of_ne hx hne).le

/-- At the critical strength, no fixed point below the double root exists. -/
theorem saddle_eq_double_of_fixed_of_le {x : ℝ}
    (hx : stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x)
    (hxle : x ≤ 25 / 34) : x = 25 / 34 := by
  have hb := stockOwnFixedPoint_bounds hx
  have hhalf := saddle_fixed_gt_half saddle_beta_pos hx
  have hxmem : x ∈ Set.Icc (1 / 2) (3 / 4) := ⟨hhalf.le, by linarith⟩
  by_contra hne
  have hneg := saddle_phi_critical_neg_of_mem_of_ne hxmem hne
  have hzero := (stockOwnFixedPoint_iff_phi hb.1 hb.2).1 hx
  linarith

/-- The least fixed point at the critical strength is exactly the double root. -/
theorem saddle_least_critical :
    stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta saddleBeta = 25 / 34 := by
  apply saddle_eq_double_of_fixed_of_le
  · exact stockOwnLeast_fixedPoint saddleGammaH_pos (by simpa using saddleTheta_pos)
      (by norm_num) saddle_beta_pos.le
  · exact stockOwnLeast_le_of_fixedPoint saddleGammaH_pos
      (by simpa using saddleTheta_pos) (by norm_num) saddle_beta_pos.le
      saddle_fixed_double_root

/-- Above the critical strength, the critical `φ` strictly decreases in the
middle regime. -/
theorem saddle_phi_lt_critical {β x : ℝ} (hβ : saddleBeta < β)
    (hx : x ∈ Set.Icc (1 / 2) (3 / 4)) :
    stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta β x <
      stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x := by
  have hm := saddle_middle_of_mem hx
  have hδ := saddle_delta_neg hm
  have hprod : 0 < (β - saddleBeta) *
      (-stockOwnDelta saddleGammaH 1 (17 / 10) saddleTheta x) :=
    mul_pos (sub_pos.mpr hβ) (neg_pos.mpr hδ)
  unfold stockOwnPhi
  nlinarith

/-- For every strength above the critical one, there is no fixed point in the
low interval up to `3 / 4`. -/
theorem saddle_not_fixed_of_beta_gt {β x : ℝ} (hβ : saddleBeta < β)
    (hxle : x ≤ 3 / 4) :
    ¬ stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta β x := by
  intro hx
  have hβpos : 0 < β := saddle_beta_pos.trans hβ
  have hb := stockOwnFixedPoint_bounds hx
  have hhalf := saddle_fixed_gt_half hβpos hx
  have hxmem : x ∈ Set.Icc (1 / 2) (3 / 4) := ⟨hhalf.le, hxle⟩
  have hlt := saddle_phi_lt_critical hβ hxmem
  have hle := saddle_phi_critical_nonpos hxmem
  have hzero := (stockOwnFixedPoint_iff_phi hb.1 hb.2).1 hx
  linarith

/-- Immediately and, in fact, globally above the critical strength, the least
fixed point has jumped strictly above `3 / 4`. -/
theorem saddle_least_gt_three_quarters {β : ℝ} (hβ : saddleBeta < β) :
    3 / 4 < stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β := by
  by_contra h
  have hle : stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β ≤ 3 / 4 :=
    le_of_not_gt h
  exact saddle_not_fixed_of_beta_gt hβ hle
    (stockOwnLeast_fixedPoint saddleGammaH_pos (by simpa using saddleTheta_pos)
      (by norm_num) (saddle_beta_pos.trans hβ).le)

/-- The explicit jump lower bound is `1 / 68`. -/
theorem saddle_least_jump_bound {β : ℝ} (hβ : saddleBeta < β) :
    1 / 68 < stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β -
      stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta saddleBeta := by
  rw [saddle_least_critical]
  have h := saddle_least_gt_three_quarters hβ
  linarith

/-- **The least own-reference fixed-point branch is discontinuous.**  At the
explicit critical strength `2 * log 2`, its value is `25 / 34`, but every value
to the right is strictly above `3 / 4`; the jump is at least `1 / 68`. -/
theorem not_continuousAt_stockOwnLeast_saddle :
    ¬ ContinuousAt (fun β => stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β)
      saddleBeta := by
  intro hcont
  have htend : Tendsto (fun β => stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β)
      (𝓝[>] saddleBeta) (𝓝 (stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta saddleBeta)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [saddle_least_critical] at htend
  have hev : ∀ᶠ β in 𝓝[>] saddleBeta,
      (3 / 4 : ℝ) ≤ stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (saddle_least_gt_three_quarters hβ).le
  have hle : (3 / 4 : ℝ) ≤ 25 / 34 := ge_of_tendsto htend hev
  norm_num at hle

/-- The critical example is non-vacuous: it has two distinct fixed points. -/
theorem saddle_two_fixedPoints_critical :
    ∃ x y : ℝ, x < y ∧
      stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x ∧
      stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta y := by
  exact ⟨25 / 34, 225 / 289, by norm_num, saddle_fixed_double_root, saddle_fixed_high_root⟩

end SafeAgents.StockChain.OwnFixedPoint.SaddleNode

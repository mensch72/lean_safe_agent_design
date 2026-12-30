import Trial.Power.Axioms.TwoRatesStockOwnOrder
import Trial.Power.Axioms.TwoRatesStockOwnSoftComparison
import Trial.Power.Axioms.TwoRatesStockOwnSmallBeta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit contraction estimates for the own-reference stock map
-/

namespace SafeAgents.StockChain.OwnFixedPoint.Contraction

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open Filter Set
open scoped Topology NNReal

variable {γh ζ γr η β : ℝ}

/-- The stock logistic function is Mathlib's real sigmoid. -/
theorem stockLogistic_eq_sigmoid (t : ℝ) :
    stockLogistic t = Real.sigmoid t := by
  simp only [stockLogistic, Real.sigmoid_def, one_div]

/-- The derivative of the real sigmoid is at most `1/4` in norm. -/
theorem norm_deriv_sigmoid_le_quarter (x : ℝ) :
    ‖deriv Real.sigmoid x‖ ≤ (1 / 4 : ℝ) := by
  rw [Real.deriv_sigmoid, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_pos x).le
      (sub_nonneg.mpr (Real.sigmoid_lt_one x).le))]
  have hp0 := Real.sigmoid_pos x
  have hp1 := Real.sigmoid_lt_one x
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- The stock logistic function is globally `1/4`-Lipschitz. -/
theorem abs_stockLogistic_sub_le_quarter (a b : ℝ) :
    |stockLogistic a - stockLogistic b| ≤ (1 / 4 : ℝ) * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.sigmoid) (s := Set.univ) (C := (1 / 4 : ℝ))
    (fun x _ => (Real.hasDerivAt_sigmoid x).differentiableAt)
    (fun x _ => norm_deriv_sigmoid_le_quarter x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, stockLogistic_eq_sigmoid] using h

/-- The two names for the clipped reference gap in the repository agree. -/
theorem stockRefGap_eq_stockOwnGap (r ℓh ℓu : ℝ) :
    SoftComparison.stockRefGap r ℓh ℓu = stockOwnGap ℓu ℓh r := rfl

/-- Ordered form of the global logistic Lipschitz bound. -/
theorem stockLogistic_sub_le_quarter_of_le {a b : ℝ} (hab : a ≤ b) :
    stockLogistic b - stockLogistic a ≤ (1 / 4 : ℝ) * (b - a) := by
  have h := abs_stockLogistic_sub_le_quarter b a
  rw [abs_of_nonneg (sub_nonneg.mpr (stockLogistic_mono hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

/-- The explicit Lipschitz constant obtained from the logistic slope `1/4`,
the clipped gap slope `1`, and the own-reference loss bound. -/
noncomputable def stockOwnContractionConstant (γh ζ γr η β : ℝ) : ℝ :=
  β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
    (4 * Real.log 2 * stockHoldLoss γh ζ γr η)

/-- An ordered Lipschitz estimate for the own-reference map.  Only the upper
endpoint `y ≤ 1` is needed; the lower endpoint is irrelevant to the loss bound. -/
theorem stockOwnNext_sub_le_of_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x y : ℝ} (hβ : 0 ≤ β) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    stockOwnNext γh ζ γr η β y - stockOwnNext γh ζ γr η β x ≤
      stockOwnContractionConstant γh ζ γr η β * (y - x) := by
  have hH : 0 < stockHoldLoss γh ζ γr η :=
    SmallBeta.stockHoldLoss_pos hγh.le hγr
  have hHU : stockHoldLoss γh ζ γr η ≤ stockUseLoss γh ζ γr η :=
    SmallBeta.stockHoldLoss_le_useLoss hγh.le hθ hγr
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_mono : stockOwnRef γh ζ γr η x ≤ stockOwnRef γh ζ γr η y :=
    SmallBeta.stockOwnRef_mono hH hHU hy1 hxy
  have hgap_mono : stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
      (stockOwnRef γh ζ γr η x) ≤
      stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
        (stockOwnRef γh ζ γr η y) :=
    SmallBeta.stockOwnGap_mono hℓ.le hr_mono
  have harg : β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
      (stockOwnRef γh ζ γr η x) ≤
      β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
        (stockOwnRef γh ζ γr η y) :=
    mul_le_mul_of_nonneg_left hgap_mono hβ
  have hnext_x : stockOwnNext γh ζ γr η β x = stockLogistic
      (β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
        (stockOwnRef γh ζ γr η x)) := by
    rw [SoftComparison.stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_stockOwnGap]
  have hnext_y : stockOwnNext γh ζ γr η β y = stockLogistic
      (β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
        (stockOwnRef γh ζ γr η y)) := by
    rw [SoftComparison.stockOwnNext_eq_stockLogistic_gap, stockRefGap_eq_stockOwnGap]
  rw [hnext_x, hnext_y]
  have hgap_le : stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
      (stockOwnRef γh ζ γr η y) -
      stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
        (stockOwnRef γh ζ γr η x) ≤
      stockOwnRef γh ζ γr η y - stockOwnRef γh ζ γr η x :=
    SmallBeta.stockOwnGap_sub_le hℓ.le hr_mono
  have href : stockOwnRef γh ζ γr η y - stockOwnRef γh ζ γr η x ≤
      (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
        (Real.log 2 * stockHoldLoss γh ζ γr η) * (y - x) := by
    have h := SmallBeta.stockOwnRef_sub_le_of_le (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) hH hHU hxy hy1 (z := 1) le_rfl (by simpa using hH)
    simpa using h
  calc
    stockLogistic (β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
          (stockOwnRef γh ζ γr η y)) -
        stockLogistic (β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
          (stockOwnRef γh ζ γr η x))
        ≤ (1 / 4 : ℝ) * (β * stockOwnGap (stockUseAfter γr)
            (stockHoldAfter γh ζ γr η) (stockOwnRef γh ζ γr η y) -
          β * stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
            (stockOwnRef γh ζ γr η x)) :=
      stockLogistic_sub_le_quarter_of_le harg
    _ = (β / 4) * (stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
          (stockOwnRef γh ζ γr η y) -
        stockOwnGap (stockUseAfter γr) (stockHoldAfter γh ζ γr η)
          (stockOwnRef γh ζ γr η x)) := by ring
    _ ≤ (β / 4) * (stockOwnRef γh ζ γr η y - stockOwnRef γh ζ γr η x) :=
      mul_le_mul_of_nonneg_left hgap_le (by positivity)
    _ ≤ (β / 4) * ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) /
          (Real.log 2 * stockHoldLoss γh ζ γr η) * (y - x)) :=
      mul_le_mul_of_nonneg_left href (by positivity)
    _ = stockOwnContractionConstant γh ζ γr η β * (y - x) := by
      unfold stockOwnContractionConstant
      field_simp [ne_of_gt hH, ne_of_gt hlog2]

/-- The own-reference map is Lipschitz on the unit interval with the explicit
constant `stockOwnContractionConstant`. -/
theorem dist_stockOwnNext_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x y : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β y) ≤
      stockOwnContractionConstant γh ζ γr η β * dist x y := by
  rcases le_total x y with hxy | hyx
  · have hT : stockOwnNext γh ζ γr η β x ≤ stockOwnNext γh ζ γr η β y :=
      stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hx hy hxy
    calc
      dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β y) =
          stockOwnNext γh ζ γr η β y - stockOwnNext γh ζ γr η β x := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hT)]
      _ ≤ stockOwnContractionConstant γh ζ γr η β * (y - x) :=
        stockOwnNext_sub_le_of_le hγh hθ hγr hβ hxy hy.2
      _ = stockOwnContractionConstant γh ζ γr η β * dist x y := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have hT : stockOwnNext γh ζ γr η β y ≤ stockOwnNext γh ζ γr η β x :=
      stockOwnNext_monotoneOn_unit hγh hθ hγr hβ hy hx hyx
    calc
      dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β y) =
          stockOwnNext γh ζ γr η β x - stockOwnNext γh ζ γr η β y := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hT)]
      _ ≤ stockOwnContractionConstant γh ζ γr η β * (x - y) :=
        stockOwnNext_sub_le_of_le hγh hθ hγr hβ hyx hx.2
      _ = stockOwnContractionConstant γh ζ γr η β * dist x y := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- The explicit contraction constant is nonnegative in the regular regime. -/
theorem stockOwnContractionConstant_nonneg
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ stockOwnContractionConstant γh ζ γr η β := by
  have hH : 0 < stockHoldLoss γh ζ γr η :=
    SmallBeta.stockHoldLoss_pos hγh.le hγr
  have hHU : stockHoldLoss γh ζ γr η ≤ stockUseLoss γh ζ γr η :=
    SmallBeta.stockHoldLoss_le_useLoss hγh.le hθ hγr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnContractionConstant
  exact div_nonneg (mul_nonneg hβ (sub_nonneg.mpr hHU)) (by positivity)

/-- Strict contraction is exactly the strict form of the universal small-β bound. -/
theorem stockOwnContractionConstant_lt_one_iff
    (hγh : 0 < γh) (hγr : 0 ≤ γr) {β : ℝ} :
    stockOwnContractionConstant γh ζ γr η β < 1 ↔
      β * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) <
        4 * Real.log 2 * stockHoldLoss γh ζ γr η := by
  have hH : 0 < stockHoldLoss γh ζ γr η :=
    SmallBeta.stockHoldLoss_pos hγh.le hγr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stockOwnContractionConstant
  rw [div_lt_one (by positivity)]

/-- One step of the own-reference map contracts the distance to any fixed point
in the unit interval. -/
theorem dist_stockOwnNext_fixedPoint_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x p : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hfix : stockOwnFixedPoint γh ζ γr η β p) :
    dist (stockOwnNext γh ζ γr η β x) p ≤
      stockOwnContractionConstant γh ζ γr η β * dist x p := by
  calc
    dist (stockOwnNext γh ζ γr η β x) p =
        dist (stockOwnNext γh ζ γr η β x) (stockOwnNext γh ζ γr η β p) :=
      congrArg (fun z => dist (stockOwnNext γh ζ γr η β x) z) hfix
    _ ≤ stockOwnContractionConstant γh ζ γr η β * dist x p :=
      dist_stockOwnNext_le hγh hθ hγr hβ hx hp

/-- Geometric error bound for the iteration from `1/2` to the least fixed point. -/
theorem dist_stockOwnIterHalf_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    dist (stockOwnIterHalf γh ζ γr η β n) (stockOwnLeast γh ζ γr η β) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n *
        dist (1 / 2) (stockOwnLeast γh ζ γr η β) := by
  have hLfix : stockOwnFixedPoint γh ζ γr η β (stockOwnLeast γh ζ γr η β) :=
    stockOwnLeast_fixedPoint hγh hθ hγr hβ
  have hLmem : stockOwnLeast γh ζ γr η β ∈ Set.Icc (0 : ℝ) 1 := by
    have h := stockOwnLeast_mem hγh hθ hγr hβ
    exact ⟨by linarith [h.1], h.2⟩
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterHalf_succ]
      have hiter : stockOwnIterHalf γh ζ γr η β n ∈ Set.Icc (0 : ℝ) 1 := by
        have h := stockOwnIterHalf_mem hγh hθ hγr hβ n
        exact ⟨by linarith [h.1], h.2.le⟩
      calc
        dist (stockOwnNext γh ζ γr η β (stockOwnIterHalf γh ζ γr η β n))
            (stockOwnLeast γh ζ γr η β) ≤
            stockOwnContractionConstant γh ζ γr η β *
              dist (stockOwnIterHalf γh ζ γr η β n) (stockOwnLeast γh ζ γr η β) :=
          dist_stockOwnNext_fixedPoint_le hγh hθ hγr hβ hiter hLmem hLfix
        _ ≤ stockOwnContractionConstant γh ζ γr η β *
            (stockOwnContractionConstant γh ζ γr η β ^ n *
              dist (1 / 2) (stockOwnLeast γh ζ γr η β)) :=
          mul_le_mul_of_nonneg_left ih hK
        _ = stockOwnContractionConstant γh ζ γr η β ^ (n + 1) *
            dist (1 / 2) (stockOwnLeast γh ζ γr η β) := by
          rw [pow_succ]
          ring

/-- Geometric error bound for the iteration from `1` to the greatest fixed point. -/
theorem dist_stockOwnIterOne_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    dist (stockOwnIterOne γh ζ γr η β n) (stockOwnGreatest γh ζ γr η β) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n *
        dist 1 (stockOwnGreatest γh ζ γr η β) := by
  have hGfix : stockOwnFixedPoint γh ζ γr η β (stockOwnGreatest γh ζ γr η β) :=
    stockOwnGreatest_fixedPoint hγh hθ hγr hβ
  have hGmem : stockOwnGreatest γh ζ γr η β ∈ Set.Icc (0 : ℝ) 1 := by
    have h := stockOwnGreatest_mem hγh hθ hγr hβ
    exact ⟨by linarith [h.1], h.2⟩
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  induction n with
  | zero => simp
  | succ n ih =>
      rw [stockOwnIterOne_succ]
      have hiter : stockOwnIterOne γh ζ γr η β n ∈ Set.Icc (0 : ℝ) 1 := by
        have h := stockOwnIterOne_mem hγh hθ hγr hβ n
        exact ⟨by linarith [h.1], h.2⟩
      calc
        dist (stockOwnNext γh ζ γr η β (stockOwnIterOne γh ζ γr η β n))
            (stockOwnGreatest γh ζ γr η β) ≤
            stockOwnContractionConstant γh ζ γr η β *
              dist (stockOwnIterOne γh ζ γr η β n) (stockOwnGreatest γh ζ γr η β) :=
          dist_stockOwnNext_fixedPoint_le hγh hθ hγr hβ hiter hGmem hGfix
        _ ≤ stockOwnContractionConstant γh ζ γr η β *
            (stockOwnContractionConstant γh ζ γr η β ^ n *
              dist 1 (stockOwnGreatest γh ζ γr η β)) :=
          mul_le_mul_of_nonneg_left ih hK
        _ = stockOwnContractionConstant γh ζ γr η β ^ (n + 1) *
            dist 1 (stockOwnGreatest γh ζ γr η β) := by
          rw [pow_succ]
          ring

/-- The iteration from `1/2` has the parameter-free initial-error bound `1/2`. -/
theorem dist_stockOwnIterHalf_le_half_mul_pow
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    dist (stockOwnIterHalf γh ζ γr η β n) (stockOwnLeast γh ζ γr η β) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) := by
  have hmem := stockOwnLeast_mem hγh hθ hγr hβ
  have hinit : dist (1 / 2) (stockOwnLeast γh ζ γr η β) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    linarith [hmem.2]
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterHalf γh ζ γr η β n) (stockOwnLeast γh ζ γr η β) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          dist (1 / 2) (stockOwnLeast γh ζ γr η β) :=
      dist_stockOwnIterHalf_le hγh hθ hγr hβ n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK n)

/-- The iteration from `1` has the parameter-free initial-error bound `1/2`. -/
theorem dist_stockOwnIterOne_le_half_mul_pow
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    dist (stockOwnIterOne γh ζ γr η β n) (stockOwnGreatest γh ζ γr η β) ≤
      stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) := by
  have hmem := stockOwnGreatest_mem hγh hθ hγr hβ
  have hinit : dist 1 (stockOwnGreatest γh ζ γr η β) ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
    linarith [hmem.1]
  have hK : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  calc
    dist (stockOwnIterOne γh ζ γr η β n) (stockOwnGreatest γh ζ γr η β) ≤
        stockOwnContractionConstant γh ζ γr η β ^ n *
          dist 1 (stockOwnGreatest γh ζ γr η β) :=
      dist_stockOwnIterOne_le hγh hθ hγr hβ n
    _ ≤ stockOwnContractionConstant γh ζ γr η β ^ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg hK n)

/-- Under strict contraction, the distance from the lower iteration to the least
fixed point tends geometrically to zero. -/
theorem tendsto_dist_stockOwnIterHalf_zero_of_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1) :
    Tendsto (fun n => dist (stockOwnIterHalf γh ζ γr η β n)
      (stockOwnLeast γh ζ γr η β)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_stockOwnIterHalf_le_half_mul_pow hγh hθ hγr hβ n) ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK
  simpa using hpow.mul_const (2⁻¹ : ℝ)

/-- Under strict contraction, the distance from the upper iteration to the greatest
fixed point tends geometrically to zero. -/
theorem tendsto_dist_stockOwnIterOne_zero_of_lt_one
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β : ℝ} (hβ : 0 ≤ β)
    (hK : stockOwnContractionConstant γh ζ γr η β < 1) :
    Tendsto (fun n => dist (stockOwnIterOne γh ζ γr η β n)
      (stockOwnGreatest γh ζ γr η β)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ stockOwnContractionConstant γh ζ γr η β :=
    stockOwnContractionConstant_nonneg hγh hθ hγr hβ
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_stockOwnIterOne_le_half_mul_pow hγh hθ hγr hβ n) ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK
  simpa using hpow.mul_const (2⁻¹ : ℝ)

/-- The hold loss in an explicit positive-discounting contraction example. -/
theorem stockHoldLoss_contraction_numeric_example :
    stockHoldLoss 1 1 (1 / 2) 1 = 7 / 8 := by
  norm_num [stockHoldLoss, stockHoldTailLoss, stockStartCount, Real.rpow_neg_one]

/-- The use loss in the same explicit contraction example. -/
theorem stockUseLoss_contraction_numeric_example :
    stockUseLoss 1 1 (1 / 2) 1 = 5 / 4 := by
  norm_num [stockUseLoss, stockUseTailLoss, stockStartCount, Real.rpow_neg_one]

/-- At `γh = ζ = η = β = 1` and `γr = 1/2`, the explicit contraction
constant is `3 / (28 log 2)`. -/
theorem stockOwnContractionConstant_numeric_example :
    stockOwnContractionConstant 1 1 (1 / 2) 1 1 = 3 / (28 * Real.log 2) := by
  unfold stockOwnContractionConstant
  rw [stockHoldLoss_contraction_numeric_example, stockUseLoss_contraction_numeric_example]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog]
  ring

/-- The explicit positive-discounting example is strictly contracting. -/
theorem stockOwnContractionConstant_numeric_example_lt_one :
    stockOwnContractionConstant 1 1 (1 / 2) 1 1 < 1 := by
  rw [stockOwnContractionConstant_numeric_example]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_one (by positivity : 0 < 28 * Real.log 2)]
  nlinarith [Real.log_two_gt_d9]

/-- Both extreme iterations have an explicit geometric error bound at the
positive-discounting parameters `γh = ζ = η = β = 1`, `γr = 1/2`. -/
theorem explicit_geometric_error_example (n : ℕ) :
    dist (stockOwnIterHalf 1 1 (1 / 2) 1 1 n)
        (stockOwnLeast 1 1 (1 / 2) 1 1) ≤
        (3 / (28 * Real.log 2)) ^ n * (1 / 2) ∧
      dist (stockOwnIterOne 1 1 (1 / 2) 1 1 n)
        (stockOwnGreatest 1 1 (1 / 2) 1 1) ≤
        (3 / (28 * Real.log 2)) ^ n * (1 / 2) := by
  have hhalf := dist_stockOwnIterHalf_le_half_mul_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 2 : ℝ)) (η := (1 : ℝ))
    (β := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
  have hone := dist_stockOwnIterOne_le_half_mul_pow
    (γh := (1 : ℝ)) (ζ := (1 : ℝ)) (γr := (1 / 2 : ℝ)) (η := (1 : ℝ))
    (β := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
  rw [stockOwnContractionConstant_numeric_example] at hhalf hone
  exact ⟨hhalf, hone⟩

end SafeAgents.StockChain.OwnFixedPoint.Contraction

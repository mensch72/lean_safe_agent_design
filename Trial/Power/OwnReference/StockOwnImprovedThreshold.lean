import Trial.Power.OwnReference.StockOwnSharpThreshold

/-!
# A strictly improved uniform loss-ratio threshold when `S < c`

The previous uniform estimate discards the constant term `S` in the hold loss.
When `S < c`, retaining it gives a strictly smaller explicit ratio bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.SharperThreshold

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.SmallBeta
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open Set Filter
open scoped Topology

/-- The improved uniform bound on `(U - H) / H` in the case `S < c`. -/
noncomputable def improvedLossRatio (S c : ℝ) : ℝ :=
  (1 - S) / S - min (1 - S) ((c - S) / S) / (2 * S + c)

/-- A nonnegative quadratic remainder estimate.  On `[0,1]` use `H ≤ 2S+c`;
on `[1,∞)` use `H ≤ (2S+c)γ²`. -/
theorem min_mul_quadratic_le {S c a d γ : ℝ}
    (hS : 0 ≤ S) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d) (hγ : 0 ≤ γ) :
    min a d * (S * (1 + γ) + c * γ ^ 2) ≤
      (2 * S + c) * (a + d * γ ^ 2) := by
  have hB : 0 ≤ 2 * S + c := by linarith
  have hm : 0 ≤ min a d := le_min ha hd
  rcases le_total γ 1 with hγ1 | hγ1
  · have hγsq : γ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hγ (sub_nonneg.mpr hγ1)]
    have hH : S * (1 + γ) + c * γ ^ 2 ≤ 2 * S + c := by
      nlinarith [mul_le_mul_of_nonneg_left hγ1 hS,
        mul_le_mul_of_nonneg_left hγsq hc]
    calc
      min a d * (S * (1 + γ) + c * γ ^ 2) ≤ min a d * (2 * S + c) :=
        mul_le_mul_of_nonneg_left hH hm
      _ = (2 * S + c) * min a d := by ring
      _ ≤ (2 * S + c) * a :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hB
      _ ≤ (2 * S + c) * (a + d * γ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB
        linarith [mul_nonneg hd (sq_nonneg γ)]
  · have hγ0 : 0 ≤ γ := zero_le_one.trans hγ1
    have hγ_le_sq : γ ≤ γ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hγ1 hγ0]
    have hone_le_sq : 1 ≤ γ ^ 2 := hγ1.trans hγ_le_sq
    have hH : S * (1 + γ) + c * γ ^ 2 ≤ (2 * S + c) * γ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hone_le_sq hS,
        mul_le_mul_of_nonneg_left hγ_le_sq hS]
    calc
      min a d * (S * (1 + γ) + c * γ ^ 2) ≤
          min a d * ((2 * S + c) * γ ^ 2) :=
        mul_le_mul_of_nonneg_left hH hm
      _ = (2 * S + c) * (min a d * γ ^ 2) := by ring
      _ ≤ (2 * S + c) * (d * γ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg γ)
      _ ≤ (2 * S + c) * (a + d * γ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hB
        linarith

/-- The improved ratio is nonnegative. -/
theorem improvedLossRatio_nonneg {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hsc : S < c) :
    0 ≤ improvedLossRatio S c := by
  have ha : 0 ≤ 1 - S := by linarith
  have hB : 0 < 2 * S + c := add_pos (mul_pos (by norm_num) hS) hc
  have hprod : min (1 - S) ((c - S) / S) * S ≤ (1 - S) * (2 * S + c) := by
    calc
      min (1 - S) ((c - S) / S) * S ≤ (1 - S) * S :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hS.le
      _ ≤ (1 - S) * (2 * S + c) := by
        apply mul_le_mul_of_nonneg_left _ ha
        linarith
  unfold improvedLossRatio
  apply sub_nonneg.mpr
  exact (div_le_div_iff₀ hB hS).2 hprod

/-- The improved ratio is strictly below the old first ratio when `S < c`. -/
theorem improvedLossRatio_lt {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hsc : S < c) :
    improvedLossRatio S c < (1 - S) / S := by
  have ha : 0 < 1 - S := by linarith
  have hd : 0 < (c - S) / S := div_pos (by linarith) hS
  have hm : 0 < min (1 - S) ((c - S) / S) := lt_min ha hd
  have hB : 0 < 2 * S + c := add_pos (mul_pos (by norm_num) hS) hc
  have hdiv : 0 < min (1 - S) ((c - S) / S) / (2 * S + c) :=
    div_pos hm hB
  unfold improvedLossRatio
  linarith

/-- The improved ratio is strictly below the previous uniform `max` bound. -/
theorem improvedLossRatio_lt_max {S c : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hsc : S < c) :
    improvedLossRatio S c < max ((1 - S) / S) ((1 - c) / c) := by
  have hle : (1 - c) / c ≤ (1 - S) / S := by
    rw [div_le_div_iff₀ hc hS]
    nlinarith
  rw [max_eq_left hle]
  exact improvedLossRatio_lt hS hS1 hc hsc

/-- Retaining the constant term in the hold loss gives a strictly stronger
uniform loss-gap estimate when `S < c`. -/
theorem loss_gap_le_improvedLossRatio {S c γ : ℝ}
    (hS : 0 < S) (hS1 : S < 1) (hc : 0 < c) (hsc : S < c) (hγ : 0 ≤ γ) :
    γ * (1 - S) + γ ^ 2 * (1 - c) ≤
      improvedLossRatio S c * (S * (1 + γ) + c * γ ^ 2) := by
  have ha : 0 ≤ 1 - S := by linarith
  have hd : 0 ≤ (c - S) / S := div_nonneg (by linarith) hS.le
  have hB : 0 < 2 * S + c := by linarith
  have hcore := min_mul_quadratic_le (S := S) (c := c) (a := 1 - S)
    (d := (c - S) / S) (γ := γ) hS.le hc.le ha hd hγ
  have hrem : min (1 - S) ((c - S) / S) / (2 * S + c) *
      (S * (1 + γ) + c * γ ^ 2) ≤ (1 - S) + (c - S) / S * γ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    simpa [mul_comm] using hcore
  have hid : (1 - S) / S * (S * (1 + γ) + c * γ ^ 2) -
      (γ * (1 - S) + γ ^ 2 * (1 - c)) =
      (1 - S) + (c - S) / S * γ ^ 2 := by
    field_simp [ne_of_gt hS]
    <;> ring
  unfold improvedLossRatio
  calc
    γ * (1 - S) + γ ^ 2 * (1 - c) =
        (1 - S) / S * (S * (1 + γ) + c * γ ^ 2) -
          ((1 - S) + (c - S) / S * γ ^ 2) := by linarith
    _ ≤ (1 - S) / S * (S * (1 + γ) + c * γ ^ 2) -
          (min (1 - S) ((c - S) / S) / (2 * S + c) *
            (S * (1 + γ) + c * γ ^ 2)) := by linarith
    _ = ((1 - S) / S - min (1 - S) ((c - S) / S) / (2 * S + c)) *
          (S * (1 + γ) + c * γ ^ 2) := by ring

/-- The improved uniform estimate for the actual own-reference stock losses. -/
theorem stockUseLoss_sub_stockHoldLoss_le_improved
    {γh ζ η : ℝ} (hγh : 0 < γh) (hθ : 0 < η / ζ) {γr : ℝ} (hγr : 0 ≤ γr)
    (hsc : stockLossS γh ζ η < stockLossC ζ η) :
    stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η ≤
      improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
        stockHoldLoss γh ζ γr η := by
  rw [stockUseLoss_sub_stockHoldLoss_eq, stockHoldLoss_eq_formula]
  exact loss_gap_le_improvedLossRatio (stockLossS_pos hγh.le)
    (stockLossS_lt_one hγh hθ) (stockLossC_pos ζ η) hsc hγr

/-- Existence and uniqueness for every nonnegative `γr` under the improved
uniform small-strength bound in the case `S < c`. -/
theorem stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_improved
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2)
    (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint γh ζ (γr : ℝ) η β x := by
  have hr : 0 ≤ (γr : ℝ) := γr.property
  have hΔ := stockUseLoss_sub_stockHoldLoss_le_improved hγh hθ hr hsc
  have hH : 0 < stockHoldLoss γh ζ (γr : ℝ) η :=
    stockHoldLoss_pos hγh.le hr
  have hmain : β * (stockUseLoss γh ζ (γr : ℝ) η -
      stockHoldLoss γh ζ (γr : ℝ) η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ (γr : ℝ) η := by
    calc
      β * (stockUseLoss γh ζ (γr : ℝ) η - stockHoldLoss γh ζ (γr : ℝ) η) ≤
          β * (improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η) *
            stockHoldLoss γh ζ (γr : ℝ) η) :=
        mul_le_mul_of_nonneg_left hΔ hβ
      _ = (β * improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η)) *
            stockHoldLoss γh ζ (γr : ℝ) η := by ring
      _ ≤ (4 * Real.log 2) * stockHoldLoss γh ζ (γr : ℝ) η :=
        mul_le_mul_of_nonneg_right hsmall hH.le
  exact existsUnique_stockOwnFixedPoint_of_small_beta hγh hζ hθ hr hβ hmain

/-- Under the improved bound, the subtype-valued map has a unique fixed point
in every `γr` fibre. -/
theorem gammaRMap_existsUnique_of_small_beta_improved
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    ∀ γr : GammaRParameter, ∃! y : StockOwnFibre,
      gammaRMap γh ζ η β hγh hθ hβ γr y = y := by
  intro γr
  obtain ⟨x, hx, hxu⟩ :=
    stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_improved
      hγh hζ hθ hβ hsc hsmall γr
  have hxhalf : 1 / 2 ≤ x :=
    stockOwnFixedPoint_ge_half hγh hθ γr.property hβ hx
  have hx1 : x ≤ 1 := (stockOwnFixedPoint_bounds hx).2.le
  let y : StockOwnFibre := ⟨x, hxhalf, hx1⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    change stockOwnNext γh ζ (γr : ℝ) η β x = x
    exact hx.symm
  · intro y' hy'
    apply Subtype.ext
    have hy'' : stockOwnFixedPoint γh ζ (γr : ℝ) η β y'.1 := by
      have hval := congrArg Subtype.val hy'
      change stockOwnNext γh ζ (γr : ℝ) η β y'.1 = y'.1 at hval
      change y'.1 = stockOwnNext γh ζ (γr : ℝ) η β y'.1
      exact hval.symm
    simpa [y] using hxu y'.1 hy''

/-- **Improved small-strength `γr` homotopy.**  If `S < c` and `β` satisfies
the improved ratio bound, the connected component through the unique
zero-discount fixed point projects onto all of `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_of_small_beta_improved
    {γh ζ η : ℝ} (hγh : 0 < γh) (hζ : 0 < ζ) (hθ : 0 < η / ζ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsc : stockLossS γh ζ η < stockLossC ζ η)
    (hsmall : β * improvedLossRatio (stockLossS γh ζ η) (stockLossC ζ η) ≤
      4 * Real.log 2) :
    Prod.fst '' connectedComponentIn (stockOwnSγr β γh ζ η)
      (0, stockLogistic (β * stockHoldAfter γh ζ 0 η)) = Set.Ici 0 := by
  have hunique := gammaRMap_existsUnique_of_small_beta_improved
    hγh hζ hθ hβ hsc hsmall
  have hx₀ : stockOwnFixedPoint γh ζ 0 η β
      (stockLogistic (β * stockHoldAfter γh ζ 0 η)) :=
    stockOwnFixedPoint_zero_discount hγh hθ β
  have hx₀half : 1 / 2 ≤ stockLogistic (β * stockHoldAfter γh ζ 0 η) :=
    stockOwnFixedPoint_ge_half hγh hθ (le_refl 0) hβ hx₀
  have hx₀1 : stockLogistic (β * stockHoldAfter γh ζ 0 η) ≤ 1 :=
    (stockOwnFixedPoint_bounds hx₀).2.le
  exact fst_connectedComponentIn_stockOwnSγr_of_unique γh ζ η β hγh hζ hθ hβ
    hunique hx₀ hx₀half hx₀1

/-- In the concrete slice `γh = 3`, `ζ = η = 1`, the first loss constant is `1/4`. -/
theorem stockLossS_three_one_one : stockLossS 3 1 1 = 1 / 4 := by
  norm_num [stockLossS, stockStartCount, Real.rpow_neg_one]

/-- In the concrete slice `ζ = η = 1`, the second loss constant is `1/2`. -/
theorem stockLossC_one_one : stockLossC 1 1 = 1 / 2 := by
  norm_num [stockLossC, Real.rpow_neg_one]

/-- The improved ratio at `S = 1/4`, `c = 1/2` is `9/4`, rather than `3`. -/
theorem improvedLossRatio_one_quarter_one_half :
    improvedLossRatio (1 / 4) (1 / 2) = 9 / 4 := by
  norm_num [improvedLossRatio, min_def]

/-- At `β = (3/2) log 2`, the previous sharp uniform hypothesis fails in the
concrete `γh = 3`, `ζ = η = 1` slice. -/
theorem old_sharp_threshold_fails_three_one_one :
    ¬ (3 / 2 * Real.log 2) *
      max ((1 - stockLossS 3 1 1) / stockLossS 3 1 1)
        ((1 - stockLossC 1 1) / stockLossC 1 1) ≤ 4 * Real.log 2 := by
  rw [stockLossS_three_one_one, stockLossC_one_one]
  norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- At `β = (3/2) log 2`, the improved uniform hypothesis holds in the
concrete `γh = 3`, `ζ = η = 1` slice. -/
theorem improved_threshold_holds_three_one_one :
    (3 / 2 * Real.log 2) *
      improvedLossRatio (stockLossS 3 1 1) (stockLossC 1 1) ≤
        4 * Real.log 2 := by
  rw [stockLossS_three_one_one, stockLossC_one_one,
    improvedLossRatio_one_quarter_one_half]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- A concrete new uniqueness regime: the old uniform criterion does not apply,
but the improved criterion gives a unique fixed point for every `γr ≥ 0`. -/
theorem existsUnique_stockOwnFixedPoint_three_one_one (γr : GammaRParameter) :
    ∃! x : ℝ, stockOwnFixedPoint 3 1 (γr : ℝ) 1 (3 / 2 * Real.log 2) x := by
  apply stockOwnFixedPoint_existsUnique_of_gammaR_small_beta_improved
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  · rw [stockLossS_three_one_one, stockLossC_one_one]
    norm_num
  · exact improved_threshold_holds_three_one_one

/-- The concrete new uniqueness regime also gives the full connected `γr`
component projection onto `[0, ∞)`. -/
theorem fst_connectedComponentIn_stockOwnSγr_three_one_one :
    Prod.fst '' connectedComponentIn
      (stockOwnSγr (3 / 2 * Real.log 2) 3 1 1)
      (0, stockLogistic ((3 / 2 * Real.log 2) * stockHoldAfter 3 1 0 1)) =
        Set.Ici 0 := by
  apply fst_connectedComponentIn_stockOwnSγr_of_small_beta_improved
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  · rw [stockLossS_three_one_one, stockLossC_one_one]
    norm_num
  · exact improved_threshold_holds_three_one_one

end SafeAgents.StockChain.OwnFixedPoint.SharperThreshold

import Trial.Power.OwnReference.StockOwnBetaStatics
import Trial.Power.OwnReference.StockOwnGammaR

/-!
# Boundary limits of own-reference maps and fixed-point selections

If the own reference at `1` is at most the use continuation power, monotonicity
makes the whole own-reference map on the unit interval constantly `1 / 2`.
This completes the degenerate large-`β` limit and gives uniform large-`γr`
collapse, including limits of arbitrary fixed-point selections.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BoundarySelectionLimits

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

variable {γh ζ γr η β x : ℝ}

/-- Below the use continuation power, the own-reference map is exactly `1 / 2`. -/
theorem stockOwnNext_eq_half_of_ref_le_use {r ℓh ℓu : ℝ} (hℓ : ℓu ≤ ℓh)
    (hr : r ≤ ℓu) (β : ℝ) :
    stockLogistic (β * stockRefGap r ℓh ℓu) = 1 / 2 := by
  rw [stockRefGap_eq_zero_of_le hℓ hr, mul_zero]
  exact stockLogistic_zero

/-- If `r(1) ≤ ℓu`, the own-reference map is constantly `1 / 2` on `[0,1]`. -/
theorem stockOwnNext_eq_half_of_ref_one_le (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (hγr : 0 ≤ γr) (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr)
    (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    stockOwnNext γh ζ γr η β x = 1 / 2 := by
  rw [stockOwnNext_eq_stockLogistic_gap]
  apply stockOwnNext_eq_half_of_ref_le_use
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le _ β
  exact (stockOwnRef_monotoneOn_unit hγh hθ hγr hx
    (by constructor <;> norm_num) hx.2).trans href

/-- Every fixed-point selection tends to `1 / 2` as `β → ∞` in the degenerate
regime `r(1) ≤ ℓu`. -/
theorem tendsto_beta_atTop_half_of_fixedPoint_selection_of_ref_one_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr)
    {f : ℝ → ℝ} (hf : ∀ β : ℝ, 0 ≤ β → stockOwnFixedPoint γh ζ γr η β (f β)) :
    Tendsto f atTop (𝓝 (1 / 2)) := by
  refine Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  have hfix := hf β hβ
  have hb := stockOwnFixedPoint_bounds hfix
  have hnext := stockOwnNext_eq_half_of_ref_one_le hγh hθ hγr href β
    ⟨hb.1.le, hb.2.le⟩
  exact (hfix.trans hnext).symm

/-- Both extreme selections tend to `1 / 2` as `β → ∞` when `r(1) ≤ ℓu`. -/
theorem tendsto_stockOwnExtremes_beta_atTop_half_of_ref_one_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr) :
    Tendsto (fun β : ℝ => stockOwnLeast γh ζ γr η β) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun β : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 (1 / 2)) := by
  constructor
  · exact tendsto_beta_atTop_half_of_fixedPoint_selection_of_ref_one_le hγh hθ hγr href
      (fun _ hβ => stockOwnLeast_fixedPoint hγh hθ hγr hβ)
  · exact tendsto_beta_atTop_half_of_fixedPoint_selection_of_ref_one_le hγh hθ hγr href
      (fun _ hβ => stockOwnGreatest_fixedPoint hγh hθ hγr hβ)

/-- Beyond the explicit large-`γr` threshold, the whole own-reference map on the
unit interval is constantly `1 / 2`, for every real strength. -/
theorem eventually_stockOwnNext_eq_half_gammar_atTop (hγh : 0 < γh)
    (hθ : 0 < η / ζ) (β : ℝ) :
    ∀ᶠ γr : ℝ in atTop, ∀ x ∈ Set.Icc 0 1,
      stockOwnNext γh ζ γr η β x = 1 / 2 := by
  filter_upwards [eventually_ge_atTop
    (max 1 (2 / (2 : ℝ) ^ (-(η / ζ))))] with γr hγr
  have hγr0 : 0 ≤ γr := by
    have h1 : (1 : ℝ) ≤ γr := (le_max_left _ _).trans hγr
    linarith
  have href := GammaRHomotopy.stockOwnRef_one_le_useAfter_of_threshold hγh.le hγr
  intro x hx
  exact stockOwnNext_eq_half_of_ref_one_le hγh hθ hγr0 href β hx

/-- On the unit interval, the own-reference map tends to `1 / 2` as `γr → ∞`. -/
theorem tendsto_stockOwnNext_gammar_atTop_half (hγh : 0 < γh) (hθ : 0 < η / ζ)
    (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun γr : ℝ => stockOwnNext γh ζ γr η β x) atTop (𝓝 (1 / 2)) := by
  refine Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
  filter_upwards [eventually_stockOwnNext_eq_half_gammar_atTop hγh hθ β] with γr hγr
  exact (hγr x hx).symm

/-- Every fixed-point selection tends to `1 / 2` as `γr → ∞`. -/
theorem tendsto_gammar_atTop_half_of_fixedPoint_selection (hγh : 0 < γh)
    (hθ : 0 < η / ζ) {β : ℝ} {f : ℝ → ℝ}
    (hf : ∀ γr : ℝ, 0 < γr → stockOwnFixedPoint γh ζ γr η β (f γr)) :
    Tendsto f atTop (𝓝 (1 / 2)) := by
  refine Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
  filter_upwards [eventually_stockOwnNext_eq_half_gammar_atTop hγh hθ β,
    eventually_gt_atTop (0 : ℝ)] with γr hmap hγr
  have hfix := hf γr hγr
  have hb := stockOwnFixedPoint_bounds hfix
  have hnext := hmap (f γr) ⟨hb.1.le, hb.2.le⟩
  exact (hfix.trans hnext).symm

/-- Both extreme selections tend to `1 / 2` as `γr → ∞`. -/
theorem tendsto_stockOwnExtremes_gammar_atTop_half (hγh : 0 < γh)
    (hθ : 0 < η / ζ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun γr : ℝ => stockOwnLeast γh ζ γr η β) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun γr : ℝ => stockOwnGreatest γh ζ γr η β) atTop (𝓝 (1 / 2)) := by
  constructor
  · exact tendsto_gammar_atTop_half_of_fixedPoint_selection hγh hθ
      (fun γr hγr => stockOwnLeast_fixedPoint hγh hθ hγr.le hβ)
  · exact tendsto_gammar_atTop_half_of_fixedPoint_selection hγh hθ
      (fun γr hγr => stockOwnGreatest_fixedPoint hγh hθ hγr.le hβ)

end SafeAgents.StockChain.OwnFixedPoint.BoundarySelectionLimits

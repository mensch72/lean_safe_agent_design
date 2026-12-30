import Trial.Power.OwnReference.StockOwnParameterEndpoints

/-!
# Arbitrary fixed-point selections at the explicit parameter endpoints

The extreme-branch limits in `StockOwnParameterEndpoints` also determine the
limit of every fixed-point selection.  The selection need not be continuous,
measurable, or even defined by a particular branch: at each parameter it may
choose any own-reference fixed point.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.EndpointSelectionLimits

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints

variable {γh ζ γr η β : ℝ}

/-- Every fixed-point selection tends to `1 / 2` as positive `γh` tends to zero.
No regularity of the selection is required. -/
theorem tendsto_gammah_zero_right_of_fixedPoint_selection
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → ℝ}
    (hf : ∀ γh : ℝ, 0 < γh → stockOwnFixedPoint γh ζ γr η β (f γh)) :
    Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨hleast, hgreatest⟩ :=
    tendsto_stockOwnExtremes_small_gammah hζ hη hγr hβ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleast hgreatest
  · filter_upwards [self_mem_nhdsWithin] with γh hγh
    exact stockOwnLeast_le_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf γh hγh)
  · filter_upwards [self_mem_nhdsWithin] with γh hγh
    exact le_stockOwnGreatest_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf γh hγh)

/-- Every fixed-point selection tends to `1 / 2` as positive `η` tends to zero.
No regularity of the selection is required. -/
theorem tendsto_eta_zero_right_of_fixedPoint_selection
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 < γr) {β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → ℝ}
    (hf : ∀ η : ℝ, 0 < η → stockOwnFixedPoint γh ζ γr η β (f η)) :
    Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨hleast, hgreatest⟩ :=
    tendsto_stockOwnExtremes_small_eta hγh hζ hγr hβ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleast hgreatest
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact stockOwnLeast_le_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf η hη)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact le_stockOwnGreatest_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf η hη)

/-- For `0 < γh ≤ 1`, every fixed-point selection tends to `1 / 2` as
`ζ → ∞`.  No regularity of the selection is required. -/
theorem tendsto_zeta_atTop_of_fixedPoint_selection
    (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η) (hγr : 0 < γr)
    {β : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf : ∀ ζ : ℝ, 0 < ζ → stockOwnFixedPoint γh ζ γr η β (f ζ)) :
    Tendsto f atTop (𝓝 (1 / 2)) := by
  obtain ⟨hleast, hgreatest⟩ :=
    tendsto_stockOwnExtremes_large_zeta hγh hγh1 hη hγr hβ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleast hgreatest
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
    exact stockOwnLeast_le_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf ζ hζ)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
    exact le_stockOwnGreatest_of_fixedPoint hγh (div_pos hη hζ) hγr.le hβ
      (hf ζ hζ)

end SafeAgents.StockChain.OwnFixedPoint.EndpointSelectionLimits

import Trial.Power.OwnReference.StockOwnBetaStatics
import Trial.Power.OwnReference.StockOwnContinuation

/-!
# Uniform zero-strength limits of own-reference fixed points

Every fixed point at nonnegative strength lies below one explicit logistic
envelope and above `1 / 2`.  The envelope tends to `1 / 2` as the strength tends
to zero.  Consequently all fixed-point selections, including selections defined
only for positive strengths, converge to `1 / 2` from the right, with a uniform
distance bound.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZeroStrengthLimit

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.Continuation

variable {γh ζ γr η : ℝ}

/-- The common logistic upper envelope for all own-reference fixed points. -/
noncomputable def stockOwnZeroStrengthEnvelope (γh ζ γr η β : ℝ) : ℝ :=
  NoDiscount.stockLogistic (β * (stockHoldAfter γh ζ γr η - stockUseAfter γr))

/-- The zero-strength envelope is continuous in the strength. -/
theorem continuous_stockOwnZeroStrengthEnvelope (γh ζ γr η : ℝ) :
    Continuous (stockOwnZeroStrengthEnvelope γh ζ γr η) := by
  unfold stockOwnZeroStrengthEnvelope
  exact continuous_stockLogistic.comp (continuous_id.mul continuous_const)

@[simp] theorem stockOwnZeroStrengthEnvelope_zero (γh ζ γr η : ℝ) :
    stockOwnZeroStrengthEnvelope γh ζ γr η 0 = 1 / 2 := by
  norm_num [stockOwnZeroStrengthEnvelope, NoDiscount.stockLogistic]

/-- The common upper envelope tends to `1 / 2` as `β → 0+`. -/
theorem tendsto_stockOwnZeroStrengthEnvelope_zero_right (γh ζ γr η : ℝ) :
    Tendsto (stockOwnZeroStrengthEnvelope γh ζ γr η) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (continuous_stockOwnZeroStrengthEnvelope γh ζ γr η).tendsto 0
  rw [stockOwnZeroStrengthEnvelope_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The distance of the common envelope from `1 / 2` tends to zero. -/
theorem tendsto_dist_stockOwnZeroStrengthEnvelope_zero_right (γh ζ γr η : ℝ) :
    Tendsto (fun β => dist (stockOwnZeroStrengthEnvelope γh ζ γr η β) (1 / 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hE := tendsto_stockOwnZeroStrengthEnvelope_zero_right γh ζ γr η
  simpa only [dist_self] using
    hE.dist (tendsto_const_nhds (x := (1 / 2 : ℝ)))

/-- Every own-reference fixed point lies in the common zero-strength envelope
interval.  The upper bound is independent of the particular fixed point. -/
theorem stockOwnFixedPoint_mem_zeroStrengthEnvelope
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    x ∈ Set.Icc (1 / 2 : ℝ) (stockOwnZeroStrengthEnvelope γh ζ γr η β) := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  constructor
  · exact stockOwnFixedPoint_ge_half hγh hθ hγr hβ hx
  · have h := stockOwnFixedPoint_le hℓ hβ hx
    simpa only [stockOwnZeroStrengthEnvelope, NoDiscount.stockLogistic] using h

/-- A uniform distance estimate for the entire fixed-point set at strength `β`. -/
theorem dist_stockOwnFixedPoint_zero_le_envelope
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    dist x (1 / 2) ≤ dist (stockOwnZeroStrengthEnvelope γh ζ γr η β) (1 / 2) := by
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr).le
  have hmem := stockOwnFixedPoint_mem_zeroStrengthEnvelope hγh hθ hγr hβ hx
  have harg : 0 ≤ β * (stockHoldAfter γh ζ γr η - stockUseAfter γr) :=
    mul_nonneg hβ (sub_nonneg.mpr hℓ)
  have hhalf : (1 / 2 : ℝ) ≤ stockOwnZeroStrengthEnvelope γh ζ γr η β := by
    have hm := NoDiscount.stockLogistic_mono harg
    have hz : NoDiscount.stockLogistic 0 = 1 / 2 := by
      norm_num [NoDiscount.stockLogistic]
    rw [hz] at hm
    simpa only [stockOwnZeroStrengthEnvelope] using hm
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.1),
    abs_of_nonneg (sub_nonneg.mpr hhalf)]
  linarith [hmem.2]

/-- Eventually all fixed points at a positive strength are simultaneously within
any prescribed distance of `1 / 2`; this is uniform over the whole fixed-point set. -/
theorem eventually_forall_fixedPoint_dist_lt_zero
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ x : ℝ,
      stockOwnFixedPoint γh ζ γr η β x → dist x (1 / 2) < ε := by
  have hlim := (tendsto_order.1
    (tendsto_dist_stockOwnZeroStrengthEnvelope_zero_right γh ζ γr η)).2 ε hε
  filter_upwards [hlim, self_mem_nhdsWithin] with β hβ hβpos
  intro x hx
  exact (dist_stockOwnFixedPoint_zero_le_envelope hγh hθ hγr hβpos.le hx).trans_lt hβ

/-- The distances from `1 / 2` of an arbitrary positive-strength fixed-point
selection tend to zero.  No value or fixed-point assumption at `β = 0` is needed. -/
theorem tendsto_dist_zero_of_fixedPoint_selection_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {f : ℝ → ℝ} (hf : ∀ β : ℝ, 0 < β → stockOwnFixedPoint γh ζ γr η β (f β)) :
    Tendsto (fun β => dist (f β) (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hdistE := tendsto_dist_stockOwnZeroStrengthEnvelope_zero_right γh ζ γr η
  refine squeeze_zero' (Filter.Eventually.of_forall fun β => dist_nonneg) ?_ hdistE
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact dist_stockOwnFixedPoint_zero_le_envelope hγh hθ hγr hβ.le (hf β hβ)

/-- Every fixed-point selection defined on positive strengths tends to `1 / 2`
as `β → 0+`, uniformly in the sense of the preceding distance theorem. -/
theorem tendsto_zero_of_fixedPoint_selection_of_pos
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {f : ℝ → ℝ} (hf : ∀ β : ℝ, 0 < β → stockOwnFixedPoint γh ζ γr η β (f β)) :
    Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) := by
  exact tendsto_iff_dist_tendsto_zero.2
    (tendsto_dist_zero_of_fixedPoint_selection_of_pos hγh hθ hγr hf)

/-- The least own-reference fixed point tends to `1 / 2` as `β → 0+`. -/
theorem tendsto_stockOwnLeast_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Tendsto (fun β => stockOwnLeast γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  exact tendsto_zero_of_fixedPoint_selection_of_pos hγh hθ hγr
    (fun _ hβ => stockOwnLeast_fixedPoint hγh hθ hγr hβ.le)

/-- The greatest own-reference fixed point tends to `1 / 2` as `β → 0+`. -/
theorem tendsto_stockOwnGreatest_zero_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr) :
    Tendsto (fun β => stockOwnGreatest γh ζ γr η β) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  exact tendsto_zero_of_fixedPoint_selection_of_pos hγh hθ hγr
    (fun _ hβ => stockOwnGreatest_fixedPoint hγh hθ hγr hβ.le)

end SafeAgents.StockChain.OwnFixedPoint.ZeroStrengthLimit

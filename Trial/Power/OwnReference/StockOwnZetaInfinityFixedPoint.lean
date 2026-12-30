import Trial.Power.OwnReference.StockOwnZetaInfinity

/-!
# Fixed-point cluster points at the large-`ζ` boundary

The pointwise limit of the own-reference map upgrades to joint asymptotic
convergence along varying parameters and varying points.  Consequently every
convergent fixed-point selection satisfies the explicit limiting equation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

/-- Joint asymptotic convergence of the own-reference map as `ζ → ∞`, with
both the parameter and the point allowed to vary. -/
theorem tendsto_stockOwnNext_atTop_of_tendsto
    {ι : Type*} {l : Filter ι} {ζs xs : ι → ℝ} {γh γr η β x : ℝ}
    (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hζ : Tendsto ζs l atTop) (hxs : Tendsto xs l (𝓝 x))
    (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun i => stockOwnNext γh (ζs i) γr η β (xs i)) l
      (𝓝 (stockZetaInfNext γh γr η β x)) := by
  have hH := (tendsto_stockHoldLoss_atTop hγh η γr).comp hζ
  have hU := (tendsto_stockUseLoss_atTop hγh η γr).comp hζ
  have hL : Tendsto (fun i => stockOwnLoss γh (ζs i) γr η (xs i)) l
      (𝓝 (stockZetaInfOwnLoss γh γr η x)) := by
    have h₁ := hxs.mul hH
    have h₂ := ((tendsto_const_nhds (x := (1 : ℝ)) (f := l)).sub hxs).mul hU
    simpa only [stockOwnLoss, stockZetaInfOwnLoss, Function.comp_def] using h₁.add h₂
  have hR : Tendsto (fun i => stockOwnRef γh (ζs i) γr η (xs i)) l
      (𝓝 (stockZetaInfOwnRef γh γr η x)) := by
    have h := hL.logb (b := 2) (stockZetaInfOwnLoss_pos γh η hγr hx).ne'
    simpa only [stockOwnRef, stockZetaInfOwnRef, Function.comp_def] using h.neg
  have hhold := (tendsto_stockHoldAfter_atTop hγh hγr η).comp hζ
  have hgap : Tendsto
      (fun i => stockRefGap (stockOwnRef γh (ζs i) γr η (xs i))
        (stockHoldAfter γh (ζs i) γr η) (stockUseAfter γr)) l
      (𝓝 (stockRefGap (stockZetaInfOwnRef γh γr η x)
        (stockZetaInfHoldAfter γh γr η) (stockUseAfter γr))) := by
    unfold stockRefGap
    exact (tendsto_const_nhds.max (hR.sub tendsto_const_nhds)).sub
      (tendsto_const_nhds.max (hR.sub hhold))
  have harg := Filter.Tendsto.const_mul β hgap
  have hlog := (continuous_stockLogistic_aux.tendsto _).comp harg
  simpa only [stockOwnNext_eq_stockLogistic_gap, stockZetaInfNext,
    Function.comp_def] using hlog

/-- Every cluster point of own-reference fixed points as `ζ → ∞` satisfies the
explicit limiting fixed-point equation.  Both sequences may vary arbitrarily. -/
theorem stockOwnFixedPoint_cluster_atTop
    {ι : Type*} {l : Filter ι} [NeBot l] {ζs xs : ι → ℝ} {γh γr η β x : ℝ}
    (hγh : 0 < γh) (hγr : 0 ≤ γr) (hζ : Tendsto ζs l atTop)
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh (ζs i) γr η β (xs i))
    (hxs : Tendsto xs l (𝓝 x)) :
    stockZetaInfFixedPoint γh γr η β x := by
  have hx0 : 0 ≤ x := ge_of_tendsto hxs (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hx1 : x ≤ 1 := le_of_tendsto hxs (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hx : x ∈ Set.Icc 0 1 := ⟨hx0, hx1⟩
  have hmap := tendsto_stockOwnNext_atTop_of_tendsto
    (γh := γh) (γr := γr) (η := η) (β := β) (x := x) hγh hγr hζ hxs hx
  have hxsmap : Tendsto (fun i => stockOwnNext γh (ζs i) γr η β (xs i)) l
      (𝓝 x) := hxs.congr' hfix
  exact tendsto_nhds_unique hxsmap hmap

/-- A convergent fixed-point selection on the physical positive-`ζ` domain
satisfies the limiting equation; its limit automatically lies in `[0, 1]`. -/
theorem stockOwnFixedPoint_tendsto_atTop
    {γh γr η β x : ℝ} {f : ℝ → ℝ} (hγh : 0 < γh) (hγr : 0 ≤ γr)
    (hf : ∀ ζ : ℝ, 0 < ζ → stockOwnFixedPoint γh ζ γr η β (f ζ))
    (hfx : Tendsto f atTop (𝓝 x)) :
    stockZetaInfFixedPoint γh γr η β x := by
  apply stockOwnFixedPoint_cluster_atTop (l := atTop (α := ℝ))
    (ζs := id) (xs := f) (γh := γh) (γr := γr) (η := η) (β := β) (x := x)
    hγh hγr tendsto_id ?_ hfx
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
  exact hf ζ hζ

end SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

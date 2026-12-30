import Trial.Power.OwnReference.StockOwnZetaInfinity

/-!
# The large-`γh` boundary of the stock own-reference map

For fixed `ζ > 0` and `η > 0`, the first negative power tends to zero as
`γh → ∞`.  The second negative power is independent of `γh`.  Consequently all
losses, the own reference, and the logistic own-reference map have explicit
pointwise limits on the unit interval.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammahInfinity

open Set Filter
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.SoftComparison

variable {γh ζ γr η β x : ℝ}

/-- The limiting hold-tail loss as `γh → ∞`. -/
noncomputable def stockGammahInfHoldTailLoss (ζ γr η : ℝ) : ℝ :=
  γr * (2 : ℝ) ^ (-(η / ζ))

/-- The limiting full hold loss as `γh → ∞`. -/
noncomputable def stockGammahInfHoldLoss (ζ γr η : ℝ) : ℝ :=
  γr ^ 2 * (2 : ℝ) ^ (-(η / ζ))

/-- The limiting full use loss as `γh → ∞`. -/
noncomputable def stockGammahInfUseLoss (ζ γr η : ℝ) : ℝ :=
  γr * (1 + γr)

/-- The limiting own loss at hold probability `x`. -/
noncomputable def stockGammahInfOwnLoss (ζ γr η x : ℝ) : ℝ :=
  x * stockGammahInfHoldLoss ζ γr η + (1 - x) * stockGammahInfUseLoss ζ γr η

/-- The limiting own reference. -/
noncomputable def stockGammahInfOwnRef (ζ γr η x : ℝ) : ℝ :=
  -Real.logb 2 (stockGammahInfOwnLoss ζ γr η x)

/-- The limiting hold continuation power. -/
noncomputable def stockGammahInfHoldAfter (ζ γr η : ℝ) : ℝ :=
  -Real.logb 2 (stockGammahInfHoldTailLoss ζ γr η)

/-- The limiting own-reference map in logistic-gap form. -/
noncomputable def stockGammahInfNext (ζ γr η β x : ℝ) : ℝ :=
  stockLogistic (β * stockRefGap (stockGammahInfOwnRef ζ γr η x)
    (stockGammahInfHoldAfter ζ γr η) (stockUseAfter γr))

/-- The limiting scalar fixed-point equation. -/
def stockGammahInfFixedPoint (ζ γr η β x : ℝ) : Prop :=
  x = stockGammahInfNext ζ γr η β x

/-- The start count tends to infinity as `γh → ∞` for positive `ζ`. -/
theorem tendsto_stockStartCount_gammah_atTop (hζ : 0 < ζ) :
    Tendsto (fun γh : ℝ => stockStartCount γh ζ) atTop atTop := by
  simpa only [stockStartCount] using
    (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_rpow_atTop hζ))

/-- The first negative power tends to zero as `γh → ∞`. -/
theorem tendsto_stockStartCount_rpow_neg_eta_div_gammah_atTop
    (hζ : 0 < ζ) (hη : 0 < η) :
    Tendsto (fun γh : ℝ => (stockStartCount γh ζ) ^ (-(η / ζ))) atTop (𝓝 0) := by
  have hθ : 0 < η / ζ := div_pos hη hζ
  simpa only [Function.comp_def] using
    (tendsto_rpow_neg_atTop hθ).comp (tendsto_stockStartCount_gammah_atTop hζ)

/-- The limiting hold-tail loss is positive for positive discounting. -/
theorem stockGammahInfHoldTailLoss_pos (ζ η : ℝ) (hγr : 0 < γr) :
    0 < stockGammahInfHoldTailLoss ζ γr η := by
  exact mul_pos hγr (Real.rpow_pos_of_pos (by norm_num) _)

/-- The limiting full hold loss is positive for positive discounting. -/
theorem stockGammahInfHoldLoss_pos (ζ η : ℝ) (hγr : 0 < γr) :
    0 < stockGammahInfHoldLoss ζ γr η := by
  exact mul_pos (pow_pos hγr 2) (Real.rpow_pos_of_pos (by norm_num) _)

/-- The limiting full use loss is positive for positive discounting. -/
theorem stockGammahInfUseLoss_pos (ζ η : ℝ) (hγr : 0 < γr) :
    0 < stockGammahInfUseLoss ζ γr η := by
  exact mul_pos hγr (by linarith)

/-- The limiting own loss is positive on the closed unit interval. -/
theorem stockGammahInfOwnLoss_pos (ζ η : ℝ) (hγr : 0 < γr)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < stockGammahInfOwnLoss ζ γr η x := by
  unfold stockGammahInfOwnLoss
  rcases hx.1.eq_or_lt with hx0 | hxpos
  · subst x
    simpa using stockGammahInfUseLoss_pos ζ η hγr
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hxpos (stockGammahInfHoldLoss_pos ζ η hγr))
      (mul_nonneg (sub_nonneg.mpr hx.2) (stockGammahInfUseLoss_pos ζ η hγr).le)

/-- The limiting own loss is continuous on the closed unit interval. -/
theorem continuousOn_stockGammahInfOwnLoss (ζ γr η : ℝ) :
    ContinuousOn (fun x => stockGammahInfOwnLoss ζ γr η x) (Set.Icc 0 1) := by
  unfold stockGammahInfOwnLoss stockGammahInfHoldLoss stockGammahInfUseLoss
  fun_prop

/-- The hold-tail loss tends to its explicit large-`γh` limit. -/
theorem tendsto_stockHoldTailLoss_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η) (γr : ℝ) :
    Tendsto (fun γh : ℝ => stockHoldTailLoss γh ζ γr η) atTop
      (𝓝 (stockGammahInfHoldTailLoss ζ γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_gammah_atTop hζ hη
  have h := hS.add (tendsto_const_nhds
    (x := γr * (2 : ℝ) ^ (-(η / ζ))) (f := atTop (α := ℝ)))
  simpa only [stockHoldTailLoss, stockGammahInfHoldTailLoss, zero_add] using h

/-- The full hold loss tends to its explicit large-`γh` limit. -/
theorem tendsto_stockHoldLoss_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η) (γr : ℝ) :
    Tendsto (fun γh : ℝ => stockHoldLoss γh ζ γr η) atTop
      (𝓝 (stockGammahInfHoldLoss ζ γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_gammah_atTop hζ hη
  have htail := tendsto_stockHoldTailLoss_gammah_atTop hζ hη γr
  have h := hS.add ((tendsto_const_nhds
    (x := γr) (f := atTop (α := ℝ))).mul htail)
  convert h using 1 <;> simp [stockHoldLoss, stockGammahInfHoldLoss,
    stockGammahInfHoldTailLoss] <;> ring

/-- The full use loss tends to its explicit large-`γh` limit. -/
theorem tendsto_stockUseLoss_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η) (γr : ℝ) :
    Tendsto (fun γh : ℝ => stockUseLoss γh ζ γr η) atTop
      (𝓝 (stockGammahInfUseLoss ζ γr η)) := by
  have hS := tendsto_stockStartCount_rpow_neg_eta_div_gammah_atTop hζ hη
  have h := hS.add (tendsto_const_nhds
    (x := γr * (1 + γr)) (f := atTop (α := ℝ)))
  convert h using 1 <;> simp [stockUseLoss, stockUseTailLoss,
    stockGammahInfUseLoss] <;> ring

/-- The mixed own loss tends to the corresponding convex combination. -/
theorem tendsto_stockOwnLoss_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η) (γr x : ℝ) :
    Tendsto (fun γh : ℝ => stockOwnLoss γh ζ γr η x) atTop
      (𝓝 (stockGammahInfOwnLoss ζ γr η x)) := by
  have hH := tendsto_stockHoldLoss_gammah_atTop hζ hη γr
  have hU := tendsto_stockUseLoss_gammah_atTop hζ hη γr
  have h := (Filter.Tendsto.const_mul x hH).add
    (Filter.Tendsto.const_mul (1 - x) hU)
  simpa only [stockOwnLoss, stockGammahInfOwnLoss] using h

/-- The limiting own reference is continuous on the closed unit interval. -/
theorem continuousOn_stockGammahInfOwnRef (ζ γr η : ℝ) (hγr : 0 < γr) :
    ContinuousOn (fun x => stockGammahInfOwnRef ζ γr η x) (Set.Icc 0 1) := by
  unfold stockGammahInfOwnRef
  apply ContinuousOn.neg
  refine (Real.continuousOn_logb (b := 2)).comp
    (continuousOn_stockGammahInfOwnLoss ζ γr η) ?_
  intro x hx
  exact (stockGammahInfOwnLoss_pos ζ η hγr hx).ne'

/-- The hold continuation power converges to its explicit logarithmic limit. -/
theorem tendsto_stockHoldAfter_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 < γr) :
    Tendsto (fun γh : ℝ => stockHoldAfter γh ζ γr η) atTop
      (𝓝 (stockGammahInfHoldAfter ζ γr η)) := by
  have h := (tendsto_stockHoldTailLoss_gammah_atTop hζ hη γr).logb (b := 2)
    (stockGammahInfHoldTailLoss_pos ζ η hγr).ne'
  simpa only [stockHoldAfter, stockGammahInfHoldAfter] using h.neg

/-- On the unit interval, the own reference converges to its explicit limit. -/
theorem tendsto_stockOwnRef_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 < γr) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun γh : ℝ => stockOwnRef γh ζ γr η x) atTop
      (𝓝 (stockGammahInfOwnRef ζ γr η x)) := by
  have h := (tendsto_stockOwnLoss_gammah_atTop hζ hη γr x).logb (b := 2)
    (stockGammahInfOwnLoss_pos ζ η hγr hx).ne'
  simpa only [stockOwnRef, stockGammahInfOwnRef] using h.neg

/-- Pointwise convergence of the own-reference map on the unit interval. -/
theorem tendsto_stockOwnNext_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 < γr) (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun γh : ℝ => stockOwnNext γh ζ γr η β x) atTop
      (𝓝 (stockGammahInfNext ζ γr η β x)) := by
  have href := tendsto_stockOwnRef_gammah_atTop hζ hη hγr hx
  have hhold := tendsto_stockHoldAfter_gammah_atTop hζ hη hγr
  have hgap : Tendsto
      (fun γh : ℝ => stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr)) atTop
      (𝓝 (stockRefGap (stockGammahInfOwnRef ζ γr η x)
        (stockGammahInfHoldAfter ζ γr η) (stockUseAfter γr))) := by
    unfold stockRefGap
    exact (tendsto_const_nhds.max (href.sub tendsto_const_nhds)).sub
      (tendsto_const_nhds.max (href.sub hhold))
  have harg := Filter.Tendsto.const_mul β hgap
  have hlog : Tendsto
      (fun γh : ℝ => stockLogistic (β * stockRefGap (stockOwnRef γh ζ γr η x)
        (stockHoldAfter γh ζ γr η) (stockUseAfter γr))) atTop
      (𝓝 (stockGammahInfNext ζ γr η β x)) := by
    exact (ZetaInfinity.continuous_stockLogistic_aux.tendsto _).comp harg
  simpa only [stockOwnNext_eq_stockLogistic_gap] using hlog

/-- The fixed-point residual converges to the limiting residual. -/
theorem tendsto_stockOwnNext_sub_self_gammah_atTop (hζ : 0 < ζ) (hη : 0 < η)
    (hγr : 0 < γr) (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun γh : ℝ => stockOwnNext γh ζ γr η β x - x) atTop
      (𝓝 (stockGammahInfNext ζ γr η β x - x)) :=
  (tendsto_stockOwnNext_gammah_atTop hζ hη hγr β hx).sub tendsto_const_nhds

/-- The limiting own-reference map is continuous on the closed unit interval. -/
theorem continuousOn_stockGammahInfNext (ζ γr η β : ℝ) (hγr : 0 < γr) :
    ContinuousOn (stockGammahInfNext ζ γr η β) (Set.Icc 0 1) := by
  have hr : ContinuousOn (fun x => stockGammahInfOwnRef ζ γr η x) (Set.Icc 0 1) :=
    continuousOn_stockGammahInfOwnRef ζ γr η hγr
  have hgap : ContinuousOn (fun x => stockRefGap (stockGammahInfOwnRef ζ γr η x)
      (stockGammahInfHoldAfter ζ γr η) (stockUseAfter γr)) (Set.Icc 0 1) := by
    unfold stockRefGap
    exact (continuousOn_const.sup (hr.sub continuousOn_const)).sub
      (continuousOn_const.sup (hr.sub continuousOn_const))
  have harg : ContinuousOn (fun x => β * stockRefGap (stockGammahInfOwnRef ζ γr η x)
      (stockGammahInfHoldAfter ζ γr η) (stockUseAfter γr)) (Set.Icc 0 1) :=
    continuousOn_const.mul hgap
  unfold stockGammahInfNext
  have hlog : ContinuousOn stockLogistic Set.univ :=
    ZetaInfinity.continuous_stockLogistic_aux.continuousOn
  simpa only [Function.comp_def] using hlog.comp harg (by intro x hx; trivial)

/-- The limiting own-reference map takes values strictly between zero and one. -/
theorem stockGammahInfNext_pos (ζ γr η β x : ℝ) :
    0 < stockGammahInfNext ζ γr η β x := by
  unfold stockGammahInfNext
  exact stockLogistic_pos _

/-- The limiting own-reference map takes values strictly below one. -/
theorem stockGammahInfNext_lt_one (ζ γr η β x : ℝ) :
    stockGammahInfNext ζ γr η β x < 1 := by
  unfold stockGammahInfNext
  exact stockLogistic_lt_one _

/-- Every limiting fixed point lies strictly between zero and one. -/
theorem stockGammahInfFixedPoint_bounds {ζ γr η β x : ℝ}
    (hx : stockGammahInfFixedPoint ζ γr η β x) : 0 < x ∧ x < 1 := by
  rw [stockGammahInfFixedPoint] at hx
  rw [hx]
  exact ⟨stockGammahInfNext_pos ζ γr η β x,
    stockGammahInfNext_lt_one ζ γr η β x⟩

/-- The limiting own-reference equation has a solution for every real strength. -/
theorem exists_stockGammahInfFixedPoint (ζ γr η β : ℝ) (hγr : 0 < γr) :
    ∃ x : ℝ, stockGammahInfFixedPoint ζ γr η β x ∧ 0 < x ∧ x < 1 := by
  have hmaps : MapsTo (stockGammahInfNext ζ γr η β) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    exact ⟨(stockGammahInfNext_pos ζ γr η β x).le,
      (stockGammahInfNext_lt_one ζ γr η β x).le⟩
  obtain ⟨x, hx, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (continuousOn_stockGammahInfNext ζ γr η β hγr) (by norm_num) hmaps
  have hfix' : stockGammahInfFixedPoint ζ γr η β x := hfix.symm
  exact ⟨x, hfix', stockGammahInfFixedPoint_bounds hfix'⟩

end SafeAgents.StockChain.OwnFixedPoint.GammahInfinity

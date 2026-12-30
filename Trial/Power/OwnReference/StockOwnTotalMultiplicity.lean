import Trial.Power.OwnReference.StockOwnGeneralMultiplicity
import Trial.Power.OwnReference.StockOwnFoldCalculus

/-!
# Total multiplicity of general-strength own-reference fixed points

The strict low- and high-reference regimes have positive `x`-derivative of
`stockOwnPhi`.  Consequently neither outer regime contains two ordered fixed
points.  These outer bounds complement the quadratic middle-regime bound in
`StockOwnGeneralMultiplicity`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.TotalMultiplicity

open Filter Function Set
open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.GeneralContinuation
open SafeAgents.StockChain.OwnFixedPoint.GeneralMultiplicity
open SafeAgents.StockChain.OwnFixedPoint.FoldCalculus
open scoped Topology

variable {γh ζ γr η β x y : ℝ}

/-- A fixed point in the strict low-reference regime. -/
def stockGeneralLowFixedPoint (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η β x ∧
    stockOwnRef γh ζ γr η x < stockUseAfter γr

/-- A fixed point in the strict high-reference regime. -/
def stockGeneralHighFixedPoint (γh ζ γr η β x : ℝ) : Prop :=
  stockOwnFixedPoint γh ζ γr η β x ∧
    stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η x

/-- Two ordered zeros are impossible when the derivative is positive throughout
the open interval between them. -/
theorem false_of_two_ordered_roots_of_hasDerivAt_pos
    {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (hdpos : ∀ t ∈ Ioo a b, 0 < d t)
    (ha : f a = 0) (hb : f b = 0) : False := by
  have hmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hab hcont hderiv hdpos
  have hlt := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [ha, hb] at hlt
  exact (lt_irrefl 0 hlt)

/-- The strict low-reference regime contains at most one fixed point. -/
theorem false_of_two_ordered_stockGeneralLowFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x y : ℝ} (hxy : x < y)
    (hx : stockGeneralLowFixedPoint γh ζ γr η β x)
    (hy : stockGeneralLowFixedPoint γh ζ γr η β y) : False := by
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => 1 / (1 - t) + 1 / t
  have hcont : ContinuousOn f (Icc x y) :=
    stockOwnPhi_continuousOn hγh.le hγr.le hxb.1 hyb.2
  have hlow : ∀ t ∈ Ioo x y, stockOwnRef γh ζ γr η t < stockUseAfter γr := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    have hty : stockOwnRef γh ζ γr η t < stockOwnRef γh ζ γr η y :=
      stockOwnRef_strictMonoOn hγh hθ hγr
        ⟨ht0.le, ht1.le⟩ ⟨hyb.1.le, hyb.2.le⟩ ht.2
    exact hty.trans hy.2
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    exact hasDerivAt_stockOwnPhi_x_of_ref_lt_use hγh.le hγr.le hℓ ht0 ht1
      (hlow t ht)
  have hdpos : ∀ t ∈ Ioo x y, 0 < d t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    dsimp [d]
    positivity
  apply false_of_two_ordered_roots_of_hasDerivAt_pos hxy hcont hderiv hdpos
  · exact (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
  · exact (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1

/-- The strict high-reference regime contains at most one fixed point. -/
theorem false_of_two_ordered_stockGeneralHighFixedPoint
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x y : ℝ} (hxy : x < y)
    (hx : stockGeneralHighFixedPoint γh ζ γr η β x)
    (hy : stockGeneralHighFixedPoint γh ζ γr η β y) : False := by
  have hxb := stockOwnFixedPoint_bounds hx.1
  have hyb := stockOwnFixedPoint_bounds hy.1
  have hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η :=
    (stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le).le
  let f : ℝ → ℝ := fun t => stockOwnPhi γh ζ γr η β t
  let d : ℝ → ℝ := fun t => 1 / (1 - t) + 1 / t
  have hcont : ContinuousOn f (Icc x y) :=
    stockOwnPhi_continuousOn hγh.le hγr.le hxb.1 hyb.2
  have hhigh : ∀ t ∈ Ioo x y,
      stockHoldAfter γh ζ γr η < stockOwnRef γh ζ γr η t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    have hxt : stockOwnRef γh ζ γr η x < stockOwnRef γh ζ γr η t :=
      stockOwnRef_strictMonoOn hγh hθ hγr
        ⟨hxb.1.le, hxb.2.le⟩ ⟨ht0.le, ht1.le⟩ ht.1
    exact hx.2.trans hxt
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt f (d t) t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    exact hasDerivAt_stockOwnPhi_x_of_hold_lt_ref hγh.le hγr.le hℓ ht0 ht1
      (hhigh t ht)
  have hdpos : ∀ t ∈ Ioo x y, 0 < d t := by
    intro t ht
    have ht0 : 0 < t := hxb.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans hyb.2
    dsimp [d]
    positivity
  apply false_of_two_ordered_roots_of_hasDerivAt_pos hxy hcont hderiv hdpos
  · exact (stockOwnFixedPoint_iff_phi hxb.1 hxb.2).1 hx.1
  · exact (stockOwnFixedPoint_iff_phi hyb.1 hyb.2).1 hy.1

end SafeAgents.StockChain.OwnFixedPoint.TotalMultiplicity

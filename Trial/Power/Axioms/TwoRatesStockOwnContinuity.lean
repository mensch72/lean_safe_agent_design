import Trial.Power.Axioms.TwoRatesStockOwnBetaStatics
import Mathlib.Topology.Order.LeftRightLim

/-!
# Continuity of the extreme own-reference fixed points

The fixed-point graph is closed on the closed unit interval.  Monotonicity in `β`
then gives left continuity of the least fixed point and right continuity of the
greatest fixed point.  At a parameter with a unique fixed point, both extreme
selections are continuous on `β ≥ 0`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.BetaContinuity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open Filter Set
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- The own-reference map is jointly continuous in strength and hold probability
at every point whose mixed loss is nonzero. -/
theorem continuousAt_stockOwnNext_pair {b y : ℝ}
    (hy : stockOwnLoss γh ζ γr η y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => stockOwnNext γh ζ γr η p.1 p.2) (b, y) := by
  have hr : ContinuousAt (fun p : ℝ × ℝ => stockOwnRef γh ζ γr η p.2) (b, y) := by
    have h := (continuousAt_stockOwnRef (x := y) hy).comp
      (continuousAt_snd (p := (b, y)))
    simpa only [Function.comp_def] using h
  have hs (ℓ : ℝ) : ContinuousAt
      (fun p : ℝ × ℝ => stockPowerScore p.1 (stockOwnRef γh ζ γr η p.2) ℓ) (b, y) := by
    have hsub : ContinuousAt (fun p : ℝ × ℝ => stockOwnRef γh ζ γr η p.2 - ℓ) (b, y) :=
      hr.sub continuousAt_const
    have hmax : ContinuousAt
        (fun p : ℝ × ℝ => max 0 (stockOwnRef γh ζ γr η p.2 - ℓ)) (b, y) :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact continuousAt_fst.neg.mul hmax
  have he (ℓ : ℝ) : ContinuousAt
      (fun p : ℝ × ℝ => Real.exp (stockPowerScore p.1 (stockOwnRef γh ζ γr η p.2) ℓ))
      (b, y) := by
    simpa only [Function.comp_def] using Real.continuous_exp.continuousAt.comp (hs ℓ)
  unfold stockOwnNext
  exact (he _).div ((he _).add (he _)) (by positivity)

/-- **Closed graph of the fixed-point relation.**  A limit of fixed points is a
fixed point; the fixed-point bounds automatically place the limiting hold
probability in the closed unit interval. -/
theorem stockOwnFixedPoint_of_tendsto_of_tendsto
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {ι : Type*} {l : Filter ι} [NeBot l] {bs xs : ι → ℝ} {b y : ℝ}
    (hb : Tendsto bs l (𝓝 b)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh ζ γr η (bs i) (xs i)) :
    stockOwnFixedPoint γh ζ γr η b y := by
  have hy0 : 0 ≤ y := ge_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hy1 : y ≤ 1 := le_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hloss : stockOwnLoss γh ζ γr η y ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh hγr ⟨hy0, hy1⟩).ne'
  have hcont := continuousAt_stockOwnNext_pair (γh := γh) (ζ := ζ) (γr := γr)
    (η := η) (b := b) hloss
  have hp : Tendsto (fun i => (bs i, xs i)) l (𝓝 (b, y)) := by
    rw [nhds_prod_eq]
    exact hb.prodMk hy
  have hnext0 := hcont.tendsto.comp hp
  have hnext : Tendsto (fun i => stockOwnNext γh ζ γr η (bs i) (xs i)) l
      (𝓝 (stockOwnNext γh ζ γr η b y)) := by
    simpa only [Function.comp_def] using hnext0
  have hys : Tendsto xs l (𝓝 (stockOwnNext γh ζ γr η b y)) :=
    Filter.Tendsto.congr'
      (f₁ := fun i => stockOwnNext γh ζ γr η (bs i) (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (stockOwnNext γh ζ γr η b y))
      (hfix.mono fun _ hi => hi.symm) hnext
  exact tendsto_nhds_unique hy hys

/-- **The least fixed point is left-continuous at every positive strength.**
No uniqueness assumption is needed. -/
theorem continuousWithinAt_stockOwnLeast_left
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hmono : MonotoneOn (fun a => stockOwnLeast γh ζ γr η a) (Ioo 0 b) := by
    intro a ha c hc hac
    exact stockOwnLeast_monotone_beta hγh hθ hγr ha.1.le hac
  have hbdd : BddAbove ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo 0 b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr ha.1.le).2
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ γr η a) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo 0 b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnLeast γh ζ γr η a) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnLeast_fixedPoint hγh hθ hγr ha.1.le
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr η b
      (sSup ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto hlim hfix
  have hle : sSup ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo 0 b) ≤
      stockOwnLeast γh ζ γr η b := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnLeast_monotone_beta hγh hθ hγr ha.1.le ha.2.le
  have hge : stockOwnLeast γh ζ γr η b ≤
      sSup ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo 0 b) :=
    stockOwnLeast_le_of_fixedPoint hγh hθ hγr hb.le hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- **The greatest fixed point is right-continuous at every nonnegative strength.**
No uniqueness assumption is needed. -/
theorem continuousWithinAt_stockOwnGreatest_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnGreatest γh ζ γr η a) (Ioo b (b + 1)) := by
    intro a ha c hc hac
    exact stockOwnGreatest_monotone_beta hγh hθ hγr (hb.trans ha.1.le) hac
  have hbdd : BddBelow ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh hθ hγr (hb.trans ha.1.le)).1
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ γr η a) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnGreatest γh ζ γr η a) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnGreatest_fixedPoint hγh hθ hγr (hb.trans ha.1.le)
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr η b
      (sInf ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto hlim hfix
  have hge : stockOwnGreatest γh ζ γr η b ≤
      sInf ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo b (b + 1)) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnGreatest_monotone_beta hγh hθ hγr hb ha.1.le
  have hle : sInf ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo b (b + 1)) ≤
      stockOwnGreatest γh ζ γr η b :=
    le_stockOwnGreatest_of_fixedPoint hγh hθ hγr hb hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- At a parameter with a unique fixed point, the least fixed point is also
right-continuous. -/
theorem continuousWithinAt_stockOwnLeast_right_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η b x →
      stockOwnFixedPoint γh ζ γr η b y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnLeast γh ζ γr η a) (Ioo b (b + 1)) := by
    intro a ha c hc hac
    exact stockOwnLeast_monotone_beta hγh hθ hγr (hb.trans ha.1.le) hac
  have hbdd : BddBelow ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr (hb.trans ha.1.le)).1
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ γr η a) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnLeast γh ζ γr η a) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnLeast_fixedPoint hγh hθ hγr (hb.trans ha.1.le)
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr η b
      (sInf ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto hlim hfix
  have heq : sInf ((fun a => stockOwnLeast γh ζ γr η a) '' Ioo b (b + 1)) =
      stockOwnLeast γh ζ γr η b :=
    hu _ _ hfixlim (stockOwnLeast_fixedPoint hγh hθ hγr hb)
  rwa [heq] at hlim

/-- At a positive parameter with a unique fixed point, the greatest fixed point
is also left-continuous. -/
theorem continuousWithinAt_stockOwnGreatest_left_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η b x →
      stockOwnFixedPoint γh ζ γr η b y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Iio b) b := by
  have hbb : b / 2 < b := by linarith
  have hnonempty : (Ioo (b / 2) b).Nonempty := nonempty_Ioo.mpr hbb
  have hmono : MonotoneOn (fun a => stockOwnGreatest γh ζ γr η a) (Ioo (b / 2) b) := by
    intro a ha c hc hac
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact stockOwnGreatest_monotone_beta hγh hθ hγr ha0 hac
  have hbdd : BddAbove ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact (stockOwnGreatest_mem hγh hθ hγr ha0).2
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ γr η a) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ γr η a (stockOwnGreatest γh ζ γr η a) := by
    filter_upwards [Ioo_mem_nhdsLT hbb] with a ha
    have ha0 : 0 ≤ a := by linarith [ha.1]
    exact stockOwnGreatest_fixedPoint hγh hθ hγr ha0
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr η b
      (sSup ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b)) :=
    stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto hlim hfix
  have heq : sSup ((fun a => stockOwnGreatest γh ζ γr η a) '' Ioo (b / 2) b) =
      stockOwnGreatest γh ζ γr η b :=
    hu _ _ hfixlim (stockOwnGreatest_fixedPoint hγh hθ hγr hb.le)
  rwa [heq] at hlim

/-- **Continuity of the least fixed point at a uniqueness parameter.**
The continuity is on the physically relevant domain `β ≥ 0`. -/
theorem continuousWithinAt_stockOwnLeast_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η b x →
      stockOwnFixedPoint γh ζ γr η b y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ici 0) b := by
  rcases hb.eq_or_lt with rfl | hbpos
  · exact continuousWithinAt_Ioi_iff_Ici.mp
      (continuousWithinAt_stockOwnLeast_right_of_unique hγh hθ hγr le_rfl hu)
  · have hleft := continuousWithinAt_stockOwnLeast_left hγh hθ hγr hbpos
    have hright := continuousWithinAt_stockOwnLeast_right_of_unique
      hγh hθ hγr hbpos.le hu
    exact (continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩).continuousWithinAt

/-- **Continuity of the greatest fixed point at a uniqueness parameter.**
The continuity is on the physically relevant domain `β ≥ 0`. -/
theorem continuousWithinAt_stockOwnGreatest_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η b x →
      stockOwnFixedPoint γh ζ γr η b y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Ici 0) b := by
  rcases hb.eq_or_lt with rfl | hbpos
  · exact continuousWithinAt_Ioi_iff_Ici.mp
      (continuousWithinAt_stockOwnGreatest_right hγh hθ hγr le_rfl)
  · have hleft := continuousWithinAt_stockOwnGreatest_left_of_unique
      hγh hθ hγr hbpos hu
    have hright := continuousWithinAt_stockOwnGreatest_right hγh hθ hγr hbpos.le
    exact (continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩).continuousWithinAt

/-- The least fixed point is continuous on `β ≥ 0` at every parameter satisfying
the explicit small-strength uniqueness bound. -/
theorem continuousWithinAt_stockOwnLeast_of_small_beta
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr η a) (Ici 0) b := by
  apply continuousWithinAt_stockOwnLeast_of_unique hγh hθ hγr hb
  intro x y hx hy
  exact SmallBeta.stockOwnFixedPoint_unique_of_small_beta hγh hθ hγr hb hsmall hx hy

/-- The greatest fixed point is continuous on `β ≥ 0` at every parameter satisfying
the explicit small-strength uniqueness bound. -/
theorem continuousWithinAt_stockOwnGreatest_of_small_beta
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    {b : ℝ} (hb : 0 ≤ b)
    (hsmall : b * (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ≤
      4 * Real.log 2 * stockHoldLoss γh ζ γr η) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr η a) (Ici 0) b := by
  apply continuousWithinAt_stockOwnGreatest_of_unique hγh hθ hγr hb
  intro x y hx hy
  exact SmallBeta.stockOwnFixedPoint_unique_of_small_beta hγh hθ hγr hb hsmall hx hy

end SafeAgents.StockChain.OwnFixedPoint.BetaContinuity

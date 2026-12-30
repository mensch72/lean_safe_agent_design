import Trial.Power.OwnReference.StockOwnBranchContinuity
import Trial.Power.OwnReference.StockOwnJointContinuity

/-!
# Extreme fixed-point branches in `γh` at arbitrary strength

The fixed-point relation is closed under joint limits in `γh` and the hold
probability. Since both extreme selections are nondecreasing in `γh`, the least
branch is left-continuous and the greatest branch is right-continuous at every
positive `γh`, without any uniqueness or small-strength assumption.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammahBranchContinuity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open Set Filter Function
open scoped Topology

variable {ζ γr η β x : ℝ}

/-- A joint limit of fixed points on a `γh`-slice is again a fixed point. -/
theorem stockOwnFixedPoint_of_tendsto_gammah
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr)
    {ι : Type*} {l : Filter ι} [NeBot l] {gs xs : ι → ℝ} {g y : ℝ}
    (hg0 : 0 < g) (hg : Tendsto gs l (𝓝 g)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint (gs i) ζ γr η β (xs i)) :
    stockOwnFixedPoint g ζ γr η β y := by
  have hy0 : 0 ≤ y := ge_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hy1 : y ≤ 1 := le_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ => stockOwnNext p.1 ζ γr η β p.2) (g, y) := by
    have hcomp := continuousAt_stockOwnJointNext_comp
      (f := fun p : ℝ × ℝ => (p.1, ζ, γr, η, β, p.2)) (a := (g, y))
      (by fun_prop)
      (show (g, ζ, γr, η, β, y) ∈ stockOwnJointDomain from
        ⟨hg0, hζ, hγr, hη, ⟨hy0, hy1⟩⟩)
    simpa only [stockOwnJointNext, Function.comp_def] using hcomp
  have hp : Tendsto (fun i => (gs i, xs i)) l (𝓝 (g, y)) := by
    rw [nhds_prod_eq]
    exact hg.prodMk hy
  have hnext0 := hcont.tendsto.comp hp
  have hnext : Tendsto (fun i => stockOwnNext (gs i) ζ γr η β (xs i)) l
      (𝓝 (stockOwnNext g ζ γr η β y)) := by
    simpa only [Function.comp_def] using hnext0
  have hys : Tendsto xs l (𝓝 (stockOwnNext g ζ γr η β y)) :=
    Filter.Tendsto.congr'
      (f₁ := fun i => stockOwnNext (gs i) ζ γr η β (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (stockOwnNext g ζ γr η β y))
      (hfix.mono fun _ hi => hi.symm) hnext
  exact tendsto_nhds_unique hy hys

/-- The least fixed point is left-continuous on every positive `γh`-slice,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnLeast_gammah_left
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnLeast a ζ γr η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hmono : MonotoneOn (fun a => stockOwnLeast a ζ γr η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_gammah_le ha.1 hac hζ (div_pos hη hζ) hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnLeast a ζ γr η β) '' Ioo 0 b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem ha.1 (div_pos hη hζ) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnLeast a ζ γr η β) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnLeast a ζ γr η β) '' Ioo 0 b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint a ζ γr η β (stockOwnLeast a ζ γr η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnLeast_fixedPoint ha.1 (div_pos hη hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint b ζ γr η β
      (sSup ((fun a => stockOwnLeast a ζ γr η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_gammah hζ hη hγr hb hb_tendsto hlim hfix
  have hle : sSup ((fun a => stockOwnLeast a ζ γr η β) '' Ioo 0 b) ≤
      stockOwnLeast b ζ γr η β := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnLeast_le_of_gammah_le ha.1 ha.2.le hζ (div_pos hη hζ) hγr hβ
  have hge : stockOwnLeast b ζ γr η β ≤
      sSup ((fun a => stockOwnLeast a ζ γr η β) '' Ioo 0 b) :=
    stockOwnLeast_le_of_fixedPoint hb (div_pos hη hζ) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- The greatest fixed point is right-continuous on every positive `γh`-slice,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnGreatest_gammah_right
    (hζ : 0 < ζ) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnGreatest a ζ γr η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnGreatest a ζ γr η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_gammah_le (hb.trans ha.1) hac hζ
      (div_pos hη hζ) hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem (hb.trans ha.1) (div_pos hη hζ) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnGreatest a ζ γr η β) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint a ζ γr η β (stockOwnGreatest a ζ γr η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnGreatest_fixedPoint (hb.trans ha.1) (div_pos hη hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint b ζ γr η β
      (sInf ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_gammah hζ hη hγr hb hb_tendsto hlim hfix
  have hge : stockOwnGreatest b ζ γr η β ≤
      sInf ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo b (b + 1)) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnGreatest_le_of_gammah_le hb ha.1.le hζ (div_pos hη hζ) hγr hβ
  have hle : sInf ((fun a => stockOwnGreatest a ζ γr η β) '' Ioo b (b + 1)) ≤
      stockOwnGreatest b ζ γr η β :=
    le_stockOwnGreatest_of_fixedPoint hb (div_pos hη hζ) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

end SafeAgents.StockChain.OwnFixedPoint.GammahBranchContinuity

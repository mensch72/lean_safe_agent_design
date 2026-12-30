import Trial.Power.OwnReference.StockOwnGeneralBetaCompactness
import Trial.Power.OwnReference.StockOwnComparativeStatics
import Mathlib.Topology.Order.LeftRightLim

/-!
# One-sided continuity of the extreme fixed points in `γr`

The own-reference map is pointwise antitone in `γr`.  The closed fixed-point
graph therefore gives right-continuity of the least selection and
left-continuity of the greatest selection, without any uniqueness hypothesis.
At a parameter with a unique fixed point both selections are continuous on the
physical half-line.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GammaRBranchContinuity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopy
open Set Filter Function
open scoped Topology

variable {γh ζ η β x : ℝ}

/-- A joint limit of fixed points on a `γr`-slice is again a fixed point. -/
theorem stockOwnFixedPoint_of_tendsto_gammaR
    (hγh : 0 < γh) {ι : Type*} {l : Filter ι} [NeBot l]
    {qs xs : ι → ℝ} {q y : ℝ} (hq : 0 ≤ q)
    (hqs : Tendsto qs l (𝓝 q)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh ζ (qs i) η β (xs i)) :
    stockOwnFixedPoint γh ζ q η β y := by
  have hy0 : 0 ≤ y := ge_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hy1 : y ≤ 1 := le_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hloss : stockOwnLoss γh ζ q η y ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh.le hq ⟨hy0, hy1⟩).ne'
  have hhold : stockHoldTailLoss γh ζ q η ≠ 0 :=
    (stockHoldTailLoss_pos hγh.le hq).ne'
  have huse : stockUseTailLoss q ≠ 0 := (stockUseTailLoss_pos hq).ne'
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ => stockOwnNext γh ζ p.1 η β p.2) (q, y) :=
    continuousAt_stockOwnNext_gammaR_pair hloss hhold huse
  have hp : Tendsto (fun i => (qs i, xs i)) l (𝓝 (q, y)) := by
    rw [nhds_prod_eq]
    exact hqs.prodMk hy
  have hnext0 := hcont.tendsto.comp hp
  have hnext : Tendsto (fun i => stockOwnNext γh ζ (qs i) η β (xs i)) l
      (𝓝 (stockOwnNext γh ζ q η β y)) := by
    simpa only [Function.comp_def] using hnext0
  have hys : Tendsto xs l (𝓝 (stockOwnNext γh ζ q η β y)) :=
    Filter.Tendsto.congr'
      (f₁ := fun i => stockOwnNext γh ζ (qs i) η β (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (stockOwnNext γh ζ q η β y))
      (hfix.mono fun _ hi => hi.symm) hnext
  exact tendsto_nhds_unique hy hys

/-- The least fixed point is right-continuous at every nonnegative `γr`,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnLeast_gammaR_right
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 ≤ b) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ a η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hanti : AntitoneOn (fun a => stockOwnLeast γh ζ a η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_gammar_le hγh hθ (hb.trans ha.1.le) hac hβ
  have hbdd : BddAbove ((fun a => stockOwnLeast γh ζ a η β) '' Ioo b (b + 1)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh hθ (hb.trans ha.1.le) hβ).2
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ a η β) (𝓝[>] b)
      (𝓝 (sSup ((fun a => stockOwnLeast γh ζ a η β) '' Ioo b (b + 1)))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ a η β (stockOwnLeast γh ζ a η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnLeast_fixedPoint hγh hθ (hb.trans ha.1.le) hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ b η β
      (sSup ((fun a => stockOwnLeast γh ζ a η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_gammaR hγh hb hb_tendsto hlim hfix
  have hle : sSup ((fun a => stockOwnLeast γh ζ a η β) '' Ioo b (b + 1)) ≤
      stockOwnLeast γh ζ b η β := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnLeast_le_of_gammar_le hγh hθ hb ha.1.le hβ
  have hge : stockOwnLeast γh ζ b η β ≤
      sSup ((fun a => stockOwnLeast γh ζ a η β) '' Ioo b (b + 1)) :=
    stockOwnLeast_le_of_fixedPoint hγh hθ hb hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- The greatest fixed point is left-continuous at every positive `γr`,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnGreatest_gammaR_left
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ a η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hanti : AntitoneOn (fun a => stockOwnGreatest γh ζ a η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_gammar_le hγh hθ ha.1.le hac hβ
  have hbdd : BddBelow ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo 0 b) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh hθ ha.1.le hβ).1
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ a η β) (𝓝[<] b)
      (𝓝 (sInf ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo 0 b))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ a η β (stockOwnGreatest γh ζ a η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnGreatest_fixedPoint hγh hθ ha.1.le hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ b η β
      (sInf ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_gammaR hγh hb.le hb_tendsto hlim hfix
  have hge : stockOwnGreatest γh ζ b η β ≤
      sInf ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo 0 b) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnGreatest_le_of_gammar_le hγh hθ ha.1.le ha.2.le hβ
  have hle : sInf ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo 0 b) ≤
      stockOwnGreatest γh ζ b η β :=
    le_stockOwnGreatest_of_fixedPoint hγh hθ hb.le hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- At a uniqueness parameter, the least branch is also left-continuous. -/
theorem continuousWithinAt_stockOwnLeast_gammaR_left_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ a η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hanti : AntitoneOn (fun a => stockOwnLeast γh ζ a η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_gammar_le hγh hθ ha.1.le hac hβ
  have hbdd : BddBelow ((fun a => stockOwnLeast γh ζ a η β) '' Ioo 0 b) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh hθ ha.1.le hβ).1
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ a η β) (𝓝[<] b)
      (𝓝 (sInf ((fun a => stockOwnLeast γh ζ a η β) '' Ioo 0 b))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ a η β (stockOwnLeast γh ζ a η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnLeast_fixedPoint hγh hθ ha.1.le hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ b η β
      (sInf ((fun a => stockOwnLeast γh ζ a η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_gammaR hγh hb.le hb_tendsto hlim hfix
  have heq : sInf ((fun a => stockOwnLeast γh ζ a η β) '' Ioo 0 b) =
      stockOwnLeast γh ζ b η β :=
    hu _ _ hfixlim (stockOwnLeast_fixedPoint hγh hθ hb.le hβ)
  rwa [heq] at hlim

/-- At a uniqueness parameter, the greatest branch is also right-continuous. -/
theorem continuousWithinAt_stockOwnGreatest_gammaR_right_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ a η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hanti : AntitoneOn (fun a => stockOwnGreatest γh ζ a η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_gammar_le hγh hθ (hb.trans ha.1.le) hac hβ
  have hbdd : BddAbove ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo b (b + 1)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh hθ (hb.trans ha.1.le) hβ).2
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ a η β) (𝓝[>] b)
      (𝓝 (sSup ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo b (b + 1)))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ a η β (stockOwnGreatest γh ζ a η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnGreatest_fixedPoint hγh hθ (hb.trans ha.1.le) hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ b η β
      (sSup ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_gammaR hγh hb hb_tendsto hlim hfix
  have heq : sSup ((fun a => stockOwnGreatest γh ζ a η β) '' Ioo b (b + 1)) =
      stockOwnGreatest γh ζ b η β :=
    hu _ _ hfixlim (stockOwnGreatest_fixedPoint hγh hθ hb hβ)
  rwa [heq] at hlim

/-- Both extreme selections are continuous at a positive `γr` with a unique
fixed point. -/
theorem continuousAt_stockOwnLeast_gammaR_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousAt (fun a => stockOwnLeast γh ζ a η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_gammaR_left_of_unique hγh hθ hβ hb hu,
      continuousWithinAt_stockOwnLeast_gammaR_right hγh hθ hβ hb.le⟩

theorem continuousAt_stockOwnGreatest_gammaR_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousAt (fun a => stockOwnGreatest γh ζ a η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnGreatest_gammaR_left hγh hθ hβ hb,
      continuousWithinAt_stockOwnGreatest_gammaR_right_of_unique hγh hθ hβ hb.le hu⟩

/-- On the physical half-line, uniqueness gives continuity of the least branch,
including at the endpoint `γr = 0`. -/
theorem continuousWithinAt_stockOwnLeast_gammaR_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ a η β) (Ici 0) b := by
  rcases hb.eq_or_lt with rfl | hbpos
  · have hright : ContinuousWithinAt (fun a => stockOwnLeast γh ζ a η β) (Ioi 0) 0 :=
      continuousWithinAt_stockOwnLeast_gammaR_right hγh hθ hβ le_rfl
    exact continuousWithinAt_Ioi_iff_Ici.mp hright
  · exact (continuousAt_stockOwnLeast_gammaR_of_unique hγh hθ hβ hbpos hu).continuousWithinAt

/-- On the physical half-line, uniqueness gives continuity of the greatest
branch, including at the endpoint `γr = 0`. -/
theorem continuousWithinAt_stockOwnGreatest_gammaR_of_unique
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ b η β x →
      stockOwnFixedPoint γh ζ b η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ a η β) (Ici 0) b := by
  rcases hb.eq_or_lt with rfl | hbpos
  · exact continuousWithinAt_Ioi_iff_Ici.mp
      (continuousWithinAt_stockOwnGreatest_gammaR_right_of_unique hγh hθ hβ le_rfl hu)
  · exact (continuousAt_stockOwnGreatest_gammaR_of_unique hγh hθ hβ hbpos hu).continuousWithinAt

end SafeAgents.StockChain.OwnFixedPoint.GammaRBranchContinuity

import Trial.Power.OwnReference.StockOwnJointContinuity
import Trial.Power.OwnReference.StockOwnComparativeStatics
import Trial.Power.OwnReference.StockOwnEtaMultiplicity
import Mathlib.Topology.Order.LeftRightLim

/-!
# Extreme fixed-point branches on general-strength parameter slices

The fixed-point graph is closed under joint parameter/probability limits.  On an
`η`-slice the least branch is therefore left-continuous and the greatest branch
right-continuous, without any uniqueness or small-strength assumption.  At a
parameter with a unique fixed point both branches are continuous.  The order in
`ζ` is reversed, so the corresponding one-sided continuity statements are
reversed as well.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterBranchContinuity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.JointContinuity
open Set Filter Function
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- A joint limit of fixed points on an `η`-slice is again a fixed point. -/
theorem stockOwnFixedPoint_of_tendsto_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr)
    {ι : Type*} {l : Filter ι} [NeBot l] {es xs : ι → ℝ} {e y : ℝ}
    (he0 : 0 < e) (he : Tendsto es l (𝓝 e)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh ζ γr (es i) β (xs i)) :
    stockOwnFixedPoint γh ζ γr e β y := by
  have hy0 : 0 ≤ y := ge_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hy1 : y ≤ 1 := le_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ => stockOwnNext γh ζ γr p.1 β p.2) (e, y) := by
    have hcomp := continuousAt_stockOwnJointNext_comp
      (f := fun p : ℝ × ℝ => (γh, ζ, γr, p.1, β, p.2)) (a := (e, y))
      (by fun_prop)
      (show (γh, ζ, γr, e, β, y) ∈ stockOwnJointDomain from
        ⟨hγh, hζ, hγr, he0, ⟨hy0, hy1⟩⟩)
    simpa only [stockOwnJointNext, Function.comp_def] using hcomp
  have hp : Tendsto (fun i => (es i, xs i)) l (𝓝 (e, y)) := by
    rw [nhds_prod_eq]
    exact he.prodMk hy
  have hnext0 := hcont.tendsto.comp hp
  have hnext : Tendsto (fun i => stockOwnNext γh ζ γr (es i) β (xs i)) l
      (𝓝 (stockOwnNext γh ζ γr e β y)) := by
    simpa only [Function.comp_def] using hnext0
  have hys : Tendsto xs l (𝓝 (stockOwnNext γh ζ γr e β y)) :=
    Filter.Tendsto.congr'
      (f₁ := fun i => stockOwnNext γh ζ γr (es i) β (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (stockOwnNext γh ζ γr e β y))
      (hfix.mono fun _ hi => hi.symm) hnext
  exact tendsto_nhds_unique hy hys

/-- The least fixed point is left-continuous on every positive `η`-slice,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnLeast_eta_left
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr a β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hmono : MonotoneOn (fun a => stockOwnLeast γh ζ γr a β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_eta_le hγh hζ ha.1 hac hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo 0 b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh (div_pos ha.1 hζ) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ γr a β) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo 0 b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ γr a β (stockOwnLeast γh ζ γr a β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnLeast_fixedPoint hγh (div_pos ha.1 hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr b β
      (sSup ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_eta hγh hζ hγr hb hb_tendsto hlim hfix
  have hle : sSup ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo 0 b) ≤
      stockOwnLeast γh ζ γr b β := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnLeast_le_of_eta_le hγh hζ ha.1 ha.2.le hγr hβ
  have hge : stockOwnLeast γh ζ γr b β ≤
      sSup ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo 0 b) :=
    stockOwnLeast_le_of_fixedPoint hγh (div_pos hb hζ) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- The greatest fixed point is right-continuous on every positive `η`-slice,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnGreatest_eta_right
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr a β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnGreatest γh ζ γr a β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_eta_le hγh hζ (hb.trans ha.1) hac hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh (div_pos (hb.trans ha.1) hζ) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ γr a β) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ γr a β (stockOwnGreatest γh ζ γr a β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnGreatest_fixedPoint hγh (div_pos (hb.trans ha.1) hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr b β
      (sInf ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_eta hγh hζ hγr hb hb_tendsto hlim hfix
  have hge : stockOwnGreatest γh ζ γr b β ≤
      sInf ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo b (b + 1)) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnGreatest_le_of_eta_le hγh hζ hb ha.1.le hγr hβ
  have hle : sInf ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo b (b + 1)) ≤
      stockOwnGreatest γh ζ γr b β :=
    le_stockOwnGreatest_of_fixedPoint hγh (div_pos hb hζ) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- Two distinct fixed points exist precisely when the fixed-point relation is
not subsingleton.  This packages the order step used by the jump criteria. -/
theorem exists_two_fixedPoints_of_not_unique
    {γh ζ γr η β : ℝ}
    (h : ¬ ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr η β x →
      stockOwnFixedPoint γh ζ γr η β y → x = y) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh ζ γr η β x ∧
      stockOwnFixedPoint γh ζ γr η β y := by
  push Not at h
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hlt, hx, hy⟩
  · exact ⟨y, x, hgt, hy, hx⟩

/-- At a uniqueness parameter, the least branch is also right-continuous in
`η`. -/
theorem continuousWithinAt_stockOwnLeast_eta_right_of_unique
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr b β x →
      stockOwnFixedPoint γh ζ γr b β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr a β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hmono : MonotoneOn (fun a => stockOwnLeast γh ζ γr a β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_eta_le hγh hζ (hb.trans ha.1) hac hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo b (b + 1)) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh (div_pos (hb.trans ha.1) hζ) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnLeast γh ζ γr a β) (𝓝[>] b)
      (𝓝 (sInf ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh ζ γr a β (stockOwnLeast γh ζ γr a β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnLeast_fixedPoint hγh (div_pos (hb.trans ha.1) hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr b β
      (sInf ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_eta hγh hζ hγr hb hb_tendsto hlim hfix
  have heq : sInf ((fun a => stockOwnLeast γh ζ γr a β) '' Ioo b (b + 1)) =
      stockOwnLeast γh ζ γr b β :=
    hu _ _ hfixlim (stockOwnLeast_fixedPoint hγh (div_pos hb hζ) hγr hβ)
  rwa [heq] at hlim

/-- At a uniqueness parameter, the greatest branch is also left-continuous in
`η`. -/
theorem continuousWithinAt_stockOwnGreatest_eta_left_of_unique
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr b β x →
      stockOwnFixedPoint γh ζ γr b β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr a β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hmono : MonotoneOn (fun a => stockOwnGreatest γh ζ γr a β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_eta_le hγh hζ ha.1 hac hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo 0 b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh (div_pos ha.1 hζ) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnGreatest γh ζ γr a β) (𝓝[<] b)
      (𝓝 (sSup ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo 0 b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh ζ γr a β (stockOwnGreatest γh ζ γr a β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnGreatest_fixedPoint hγh (div_pos ha.1 hζ) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh ζ γr b β
      (sSup ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_eta hγh hζ hγr hb hb_tendsto hlim hfix
  have heq : sSup ((fun a => stockOwnGreatest γh ζ γr a β) '' Ioo 0 b) =
      stockOwnGreatest γh ζ γr b β :=
    hu _ _ hfixlim (stockOwnGreatest_fixedPoint hγh (div_pos hb hζ) hγr hβ)
  rwa [heq] at hlim

/-- Both extreme selections are continuous at an `η` with a unique fixed point. -/
theorem continuousAt_stockOwnLeast_eta_of_unique
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr b β x →
      stockOwnFixedPoint γh ζ γr b β y → x = y) :
    ContinuousAt (fun a => stockOwnLeast γh ζ γr a β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_eta_left hγh hζ hγr hβ hb,
      continuousWithinAt_stockOwnLeast_eta_right_of_unique hγh hζ hγr hβ hb hu⟩

/-- Both extreme selections are continuous at an `η` with a unique fixed point. -/
theorem continuousAt_stockOwnGreatest_eta_of_unique
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh ζ γr b β x →
      stockOwnFixedPoint γh ζ γr b β y → x = y) :
    ContinuousAt (fun a => stockOwnGreatest γh ζ γr a β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnGreatest_eta_left_of_unique hγh hζ hγr hβ hb hu,
      continuousWithinAt_stockOwnGreatest_eta_right hγh hζ hγr hβ hb⟩

/-- Failure of right-continuity of the least `η`-branch forces two fixed points
at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_eta_right
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnLeast γh ζ γr a β) (Ioi b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh ζ γr b β x ∧
      stockOwnFixedPoint γh ζ γr b β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnLeast_eta_right_of_unique
    hγh hζ hγr hβ hb hu)

/-- Failure of left-continuity of the greatest `η`-branch forces two fixed
points at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_eta_left
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh ζ γr a β) (Iio b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh ζ γr b β x ∧
      stockOwnFixedPoint γh ζ γr b β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnGreatest_eta_left_of_unique
    hγh hζ hγr hβ hb hu)

/-- Any ordinary discontinuity of the least `η`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnLeast γh ζ γr a β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh ζ γr b β x ∧
      stockOwnFixedPoint γh ζ γr b β y := by
  apply exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_eta_right
    hγh hζ hγr hβ hb
  intro hright
  apply hcont
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_eta_left hγh hζ hγr hβ hb, hright⟩

/-- Any ordinary discontinuity of the greatest `η`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnGreatest_eta
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnGreatest γh ζ γr a β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh ζ γr b β x ∧
      stockOwnFixedPoint γh ζ γr b β y := by
  apply exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_eta_left
    hγh hζ hγr hβ hb
  intro hleft
  apply hcont
  exact continuousAt_iff_continuous_left'_right'.2
    ⟨hleft, continuousWithinAt_stockOwnGreatest_eta_right hγh hζ hγr hβ hb⟩

/-- In the explicit example, the two extreme branches coincide throughout the
verified uniqueness region `0 < η ≤ 1`. -/
theorem stockOwnLeast_eq_stockOwnGreatest_eta_le_one_example {e : ℝ}
    (he : 0 < e) (hele : e ≤ 1) :
    stockOwnLeast 3 1 (9 / 5) e (2 * Real.log 2) =
      stockOwnGreatest 3 1 (9 / 5) e (2 * Real.log 2) := by
  obtain ⟨w, _hw, hu⟩ :=
    SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity.existsUnique_stockOwnFixedPoint_eta_le_one_example he hele
  exact (hu _ (stockOwnLeast_fixedPoint (by norm_num)
      (div_pos he (by norm_num)) (by norm_num) (by positivity))).trans
    (hu _ (stockOwnGreatest_fixedPoint (by norm_num)
      (div_pos he (by norm_num)) (by norm_num) (by positivity))).symm

/-- The least branch is continuous at every point of the explicit example's
verified uniqueness region. -/
theorem continuousAt_stockOwnLeast_eta_le_one_example {e : ℝ}
    (he : 0 < e) (hele : e ≤ 1) :
    ContinuousAt (fun a => stockOwnLeast 3 1 (9 / 5) a (2 * Real.log 2)) e := by
  apply continuousAt_stockOwnLeast_eta_of_unique
    (by norm_num) (by norm_num) (by norm_num) (by positivity) he
  intro x y hx hy
  obtain ⟨w, _hw, hu⟩ :=
    SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity.existsUnique_stockOwnFixedPoint_eta_le_one_example he hele
  exact (hu x hx).trans (hu y hy).symm

/-- The greatest branch is continuous at every point of the explicit example's
verified uniqueness region. -/
theorem continuousAt_stockOwnGreatest_eta_le_one_example {e : ℝ}
    (he : 0 < e) (hele : e ≤ 1) :
    ContinuousAt (fun a => stockOwnGreatest 3 1 (9 / 5) a (2 * Real.log 2)) e := by
  apply continuousAt_stockOwnGreatest_eta_of_unique
    (by norm_num) (by norm_num) (by norm_num) (by positivity) he
  intro x y hx hy
  obtain ⟨w, _hw, hu⟩ :=
    SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity.existsUnique_stockOwnFixedPoint_eta_le_one_example he hele
  exact (hu x hx).trans (hu y hy).symm

/-- Near `η = 3`, the persistent three-root example separates the least and
greatest branches strictly.  This is a multiplicity statement; by itself it
does not assert that either extreme branch has a jump. -/
theorem eventually_stockOwnLeast_lt_stockOwnGreatest_eta_example :
    ∀ᶠ e in 𝓝 (3 : ℝ),
      stockOwnLeast 3 1 (9 / 5) e (2 * Real.log 2) <
        stockOwnGreatest 3 1 (9 / 5) e (2 * Real.log 2) := by
  filter_upwards [
    SafeAgents.StockChain.OwnFixedPoint.EtaMultiplicity.eventually_exists_three_stockOwnFixedPoint_eta,
    Ioi_mem_nhds (show (0 : ℝ) < 3 by norm_num)] with e h he
  obtain ⟨x, y, z, hxa, hxb, hyb, hyc, hzc, hzd, hx, hy, hz⟩ := h
  have hle : stockOwnLeast 3 1 (9 / 5) e (2 * Real.log 2) ≤ x :=
    stockOwnLeast_le_of_fixedPoint (by norm_num) (div_pos he (by norm_num))
      (by norm_num) (by positivity) hx
  have hge : z ≤ stockOwnGreatest 3 1 (9 / 5) e (2 * Real.log 2) :=
    le_stockOwnGreatest_of_fixedPoint (by norm_num) (div_pos he (by norm_num))
      (by norm_num) (by positivity) hz
  have hxz : x < z := by linarith
  exact hle.trans_lt (hxz.trans_le hge)

/-- A joint limit of fixed points on a `ζ`-slice is again a fixed point. -/
theorem stockOwnFixedPoint_of_tendsto_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    {ι : Type*} {l : Filter ι} [NeBot l] {zs xs : ι → ℝ} {z y : ℝ}
    (hz0 : 0 < z) (hz : Tendsto zs l (𝓝 z)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, stockOwnFixedPoint γh (zs i) γr η β (xs i)) :
    stockOwnFixedPoint γh z γr η β y := by
  have hy0 : 0 ≤ y := ge_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).1.le)
  have hy1 : y ≤ 1 := le_of_tendsto hy (hfix.mono fun _ hi =>
    (stockOwnFixedPoint_bounds hi).2.le)
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ => stockOwnNext γh p.1 γr η β p.2) (z, y) := by
    have hcomp := continuousAt_stockOwnJointNext_comp
      (f := fun p : ℝ × ℝ => (γh, p.1, γr, η, β, p.2)) (a := (z, y))
      (by fun_prop)
      (show (γh, z, γr, η, β, y) ∈ stockOwnJointDomain from
        ⟨hγh, hz0, hγr, hη, ⟨hy0, hy1⟩⟩)
    simpa only [stockOwnJointNext, Function.comp_def] using hcomp
  have hp : Tendsto (fun i => (zs i, xs i)) l (𝓝 (z, y)) := by
    rw [nhds_prod_eq]
    exact hz.prodMk hy
  have hnext0 := hcont.tendsto.comp hp
  have hnext : Tendsto (fun i => stockOwnNext γh (zs i) γr η β (xs i)) l
      (𝓝 (stockOwnNext γh z γr η β y)) := by
    simpa only [Function.comp_def] using hnext0
  have hys : Tendsto xs l (𝓝 (stockOwnNext γh z γr η β y)) :=
    Filter.Tendsto.congr'
      (f₁ := fun i => stockOwnNext γh (zs i) γr η β (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (stockOwnNext γh z γr η β y))
      (hfix.mono fun _ hi => hi.symm) hnext
  exact tendsto_nhds_unique hy hys

/-- The least fixed point is right-continuous on every positive `ζ`-slice,
without a uniqueness assumption.  The side is reversed from the `η`-slice
because both extreme branches are antitone in `ζ`. -/
theorem continuousWithinAt_stockOwnLeast_zeta_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnLeast γh a γr η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hanti : AntitoneOn (fun a => stockOwnLeast γh a γr η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_zeta_le hγh (hb.trans ha.1) hac hη hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnLeast γh a γr η β) '' Ioo b (b + 1)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh (div_pos hη (hb.trans ha.1)) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnLeast γh a γr η β) (𝓝[>] b)
      (𝓝 (sSup ((fun a => stockOwnLeast γh a γr η β) '' Ioo b (b + 1)))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh a γr η β (stockOwnLeast γh a γr η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnLeast_fixedPoint hγh (div_pos hη (hb.trans ha.1)) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh b γr η β
      (sSup ((fun a => stockOwnLeast γh a γr η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_zeta hγh hη hγr hb hb_tendsto hlim hfix
  have hle : sSup ((fun a => stockOwnLeast γh a γr η β) '' Ioo b (b + 1)) ≤
      stockOwnLeast γh b γr η β := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnLeast_le_of_zeta_le hγh hb ha.1.le hη hγr hβ
  have hge : stockOwnLeast γh b γr η β ≤
      sSup ((fun a => stockOwnLeast γh a γr η β) '' Ioo b (b + 1)) :=
    stockOwnLeast_le_of_fixedPoint hγh (div_pos hη hb) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- The greatest fixed point is left-continuous on every positive `ζ`-slice,
without a uniqueness assumption. -/
theorem continuousWithinAt_stockOwnGreatest_zeta_left
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh a γr η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hanti : AntitoneOn (fun a => stockOwnGreatest γh a γr η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_zeta_le hγh ha.1 hac hη hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnGreatest γh a γr η β) '' Ioo 0 b) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh (div_pos hη ha.1) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnGreatest γh a γr η β) (𝓝[<] b)
      (𝓝 (sInf ((fun a => stockOwnGreatest γh a γr η β) '' Ioo 0 b))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh a γr η β (stockOwnGreatest γh a γr η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnGreatest_fixedPoint hγh (div_pos hη ha.1) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh b γr η β
      (sInf ((fun a => stockOwnGreatest γh a γr η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_zeta hγh hη hγr hb hb_tendsto hlim hfix
  have hge : stockOwnGreatest γh b γr η β ≤
      sInf ((fun a => stockOwnGreatest γh a γr η β) '' Ioo 0 b) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    exact stockOwnGreatest_le_of_zeta_le hγh ha.1 ha.2.le hη hγr hβ
  have hle : sInf ((fun a => stockOwnGreatest γh a γr η β) '' Ioo 0 b) ≤
      stockOwnGreatest γh b γr η β :=
    le_stockOwnGreatest_of_fixedPoint hγh (div_pos hη hb) hγr hβ hfixlim
  rwa [le_antisymm hle hge] at hlim

end SafeAgents.StockChain.OwnFixedPoint.ParameterBranchContinuity

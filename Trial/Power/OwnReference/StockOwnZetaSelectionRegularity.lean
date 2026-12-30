import Trial.Power.OwnReference.StockOwnBranchContinuity

/-!
# Regularity of the extreme fixed-point selections in `ζ`

Both extreme selections are antitone in `ζ`.  The closed fixed-point graph gives
right-continuity of the least selection and left-continuity of the greatest
selection without any uniqueness assumption (in
`StockOwnBranchContinuity`).  This file proves the complementary one-sided
statements at a parameter with a unique fixed point, and hence continuity of
both selections there.  It also records the exact jump/multiplicity criterion:
a discontinuity on the side not already controlled by monotonicity forces two
distinct fixed points at the parameter itself.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ZetaSelectionRegularity

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.ComparativeStatics
open SafeAgents.StockChain.OwnFixedPoint.ParameterBranchContinuity
open Set Filter Function
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-- At a uniqueness parameter, the least fixed point is also left-continuous
in `ζ`. -/
theorem continuousWithinAt_stockOwnLeast_zeta_left_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh a γr η β) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hanti : AntitoneOn (fun a => stockOwnLeast γh a γr η β) (Ioo 0 b) := by
    intro a ha c _ hac
    exact stockOwnLeast_le_of_zeta_le hγh ha.1 hac hη hγr hβ
  have hbdd : BddBelow ((fun a => stockOwnLeast γh a γr η β) '' Ioo 0 b) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnLeast_mem hγh (div_pos hη ha.1) hγr hβ).1
  have hlim : Tendsto (fun a => stockOwnLeast γh a γr η β) (𝓝[<] b)
      (𝓝 (sInf ((fun a => stockOwnLeast γh a γr η β) '' Ioo 0 b))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      stockOwnFixedPoint γh a γr η β (stockOwnLeast γh a γr η β) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    exact stockOwnLeast_fixedPoint hγh (div_pos hη ha.1) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh b γr η β
      (sInf ((fun a => stockOwnLeast γh a γr η β) '' Ioo 0 b)) :=
    stockOwnFixedPoint_of_tendsto_zeta hγh hη hγr hb hb_tendsto hlim hfix
  have heq : sInf ((fun a => stockOwnLeast γh a γr η β) '' Ioo 0 b) =
      stockOwnLeast γh b γr η β :=
    hu _ _ hfixlim (stockOwnLeast_fixedPoint hγh (div_pos hη hb) hγr hβ)
  rwa [heq] at hlim

/-- At a uniqueness parameter, the greatest fixed point is also
right-continuous in `ζ`. -/
theorem continuousWithinAt_stockOwnGreatest_zeta_right_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh a γr η β) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have hanti : AntitoneOn (fun a => stockOwnGreatest γh a γr η β) (Ioo b (b + 1)) := by
    intro a ha c _ hac
    exact stockOwnGreatest_le_of_zeta_le hγh (hb.trans ha.1) hac hη hγr hβ
  have hbdd : BddAbove ((fun a => stockOwnGreatest γh a γr η β) '' Ioo b (b + 1)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact (stockOwnGreatest_mem hγh (div_pos hη (hb.trans ha.1)) hγr hβ).2
  have hlim : Tendsto (fun a => stockOwnGreatest γh a γr η β) (𝓝[>] b)
      (𝓝 (sSup ((fun a => stockOwnGreatest γh a γr η β) '' Ioo b (b + 1)))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      stockOwnFixedPoint γh a γr η β (stockOwnGreatest γh a γr η β) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    exact stockOwnGreatest_fixedPoint hγh (div_pos hη (hb.trans ha.1)) hγr hβ
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : stockOwnFixedPoint γh b γr η β
      (sSup ((fun a => stockOwnGreatest γh a γr η β) '' Ioo b (b + 1))) :=
    stockOwnFixedPoint_of_tendsto_zeta hγh hη hγr hb hb_tendsto hlim hfix
  have heq : sSup ((fun a => stockOwnGreatest γh a γr η β) '' Ioo b (b + 1)) =
      stockOwnGreatest γh b γr η β :=
    hu _ _ hfixlim (stockOwnGreatest_fixedPoint hγh (div_pos hη hb) hγr hβ)
  rwa [heq] at hlim

/-- The least extreme selection is continuous at every positive `ζ` whose
fixed point is unique. -/
theorem continuousAt_stockOwnLeast_zeta_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousAt (fun a => stockOwnLeast γh a γr η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnLeast_zeta_left_of_unique hγh hη hγr hβ hb hu,
      continuousWithinAt_stockOwnLeast_zeta_right hγh hη hγr hβ hb⟩

/-- The greatest extreme selection is continuous at every positive `ζ` whose
fixed point is unique. -/
theorem continuousAt_stockOwnGreatest_zeta_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousAt (fun a => stockOwnGreatest γh a γr η β) b :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_stockOwnGreatest_zeta_left hγh hη hγr hβ hb,
      continuousWithinAt_stockOwnGreatest_zeta_right_of_unique hγh hη hγr hβ hb hu⟩

/-- On the physical parameter half-line, uniqueness gives continuity of the
least selection, restricted to that half-line. -/
theorem continuousWithinAt_stockOwnLeast_zeta_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnLeast γh a γr η β) (Ioi 0) b :=
  (continuousAt_stockOwnLeast_zeta_of_unique hγh hη hγr hβ hb hu).continuousWithinAt

/-- On the physical parameter half-line, uniqueness gives continuity of the
greatest selection, restricted to that half-line. -/
theorem continuousWithinAt_stockOwnGreatest_zeta_of_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hu : ∀ x y : ℝ, stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousWithinAt (fun a => stockOwnGreatest γh a γr η β) (Ioi 0) b :=
  (continuousAt_stockOwnGreatest_zeta_of_unique hγh hη hγr hβ hb hu).continuousWithinAt

/-- Failure of left-continuity of the least `ζ`-branch forces two fixed points
at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnLeast_zeta_left
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnLeast γh a γr η β) (Iio b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh b γr η β x ∧
      stockOwnFixedPoint γh b γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnLeast_zeta_left_of_unique
    hγh hη hγr hβ hb hu)

/-- Failure of right-continuity of the greatest `ζ`-branch forces two fixed
points at the parameter itself. -/
theorem exists_two_fixedPoints_of_not_continuousWithinAt_stockOwnGreatest_zeta_right
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousWithinAt (fun a => stockOwnGreatest γh a γr η β) (Ioi b) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh b γr η β x ∧
      stockOwnFixedPoint γh b γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousWithinAt_stockOwnGreatest_zeta_right_of_unique
    hγh hη hγr hβ hb hu)

/-- Any ordinary discontinuity of the least `ζ`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnLeast γh a γr η β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh b γr η β x ∧
      stockOwnFixedPoint γh b γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousAt_stockOwnLeast_zeta_of_unique hγh hη hγr hβ hb hu)

/-- Any ordinary discontinuity of the greatest `ζ`-branch forces multiplicity. -/
theorem exists_two_fixedPoints_of_not_continuousAt_stockOwnGreatest_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    {b : ℝ} (hb : 0 < b)
    (hcont : ¬ ContinuousAt (fun a => stockOwnGreatest γh a γr η β) b) :
    ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh b γr η β x ∧
      stockOwnFixedPoint γh b γr η β y := by
  apply exists_two_fixedPoints_of_not_unique
  intro hu
  exact hcont (continuousAt_stockOwnGreatest_zeta_of_unique hγh hη hγr hβ hb hu)

/-- The two extreme selections separate strictly exactly when there are two
ordered fixed points.  In particular, their equality is a usable uniqueness
criterion on every positive `ζ`-fibre. -/
theorem stockOwnLeast_lt_stockOwnGreatest_iff_exists_two_fixedPoints
    (hγh : 0 < γh) {b : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hγr : 0 ≤ γr) (hβ : 0 ≤ β) :
    stockOwnLeast γh b γr η β < stockOwnGreatest γh b γr η β ↔
      ∃ x y : ℝ, x < y ∧ stockOwnFixedPoint γh b γr η β x ∧
        stockOwnFixedPoint γh b γr η β y := by
  constructor
  · intro h
    exact ⟨stockOwnLeast γh b γr η β, stockOwnGreatest γh b γr η β, h,
      stockOwnLeast_fixedPoint hγh (div_pos hη hb) hγr hβ,
      stockOwnGreatest_fixedPoint hγh (div_pos hη hb) hγr hβ⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact (stockOwnLeast_le_of_fixedPoint hγh (div_pos hη hb) hγr hβ hx).trans_lt
      (hxy.trans_le (le_stockOwnGreatest_of_fixedPoint hγh (div_pos hη hb) hγr hβ hy))

/-- If every positive `ζ`-fibre has a unique fixed point, the least selection
is continuous on the whole physical parameter half-line. -/
theorem continuousOn_stockOwnLeast_zeta_of_forall_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousOn (fun a => stockOwnLeast γh a γr η β) (Ioi 0) := by
  intro b hb
  exact (continuousAt_stockOwnLeast_zeta_of_unique hγh hη hγr hβ hb (hu b hb)).continuousWithinAt

/-- If every positive `ζ`-fibre has a unique fixed point, the greatest selection
is continuous on the whole physical parameter half-line. -/
theorem continuousOn_stockOwnGreatest_zeta_of_forall_unique
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ContinuousOn (fun a => stockOwnGreatest γh a γr η β) (Ioi 0) := by
  intro b hb
  exact (continuousAt_stockOwnGreatest_zeta_of_unique hγh hη hγr hβ hb (hu b hb)).continuousWithinAt

/-- Fibre-wise uniqueness on the positive half-line yields a continuous
fixed-point selection there; no contraction or small-strength bound is needed. -/
theorem exists_continuousOn_stockOwnFixedPointSelection_zeta
    (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr) (hβ : 0 ≤ β)
    (hu : ∀ b ∈ Ioi (0 : ℝ), ∀ x y : ℝ,
      stockOwnFixedPoint γh b γr η β x →
      stockOwnFixedPoint γh b γr η β y → x = y) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioi 0) ∧
      (∀ b ∈ Ioi (0 : ℝ), stockOwnFixedPoint γh b γr η β (f b)) ∧
      ∀ b ∈ Ioi (0 : ℝ), ∀ x : ℝ,
        stockOwnFixedPoint γh b γr η β x → x = f b := by
  refine ⟨fun b => stockOwnLeast γh b γr η β,
    continuousOn_stockOwnLeast_zeta_of_forall_unique hγh hη hγr hβ hu, ?_, ?_⟩
  · intro b hb
    exact stockOwnLeast_fixedPoint hγh (div_pos hη hb) hγr hβ
  · intro b hb x hx
    exact hu b hb x _ hx (stockOwnLeast_fixedPoint hγh (div_pos hη hb) hγr hβ)

end SafeAgents.StockChain.OwnFixedPoint.ZetaSelectionRegularity
